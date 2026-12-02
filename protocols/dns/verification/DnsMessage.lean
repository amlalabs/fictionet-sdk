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
end, opt_present}` in `protocols/dns/src/dns/message.rs` end-to-end across all five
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
      simp [dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.full, hs, ho]
  unfold dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.byte
    dns_message.ReadMessage.advance_byte
  rcases hst with ⟨hs, rfl⟩ | ⟨hs, rfl⟩ | ⟨hs, rfl⟩
  · have hne12 : h1 ≠ 12#usize := fun h => by have := congrArg UScalar.val h; simp at this; omega
    simp [hfull, lift, ho1, core.option.Option.ok_or, Library.result_branch_ok, hs,
      Array.to_slice_mut, core.slice.Slice.get_mut, Slice.getElem?_Usize_eq,
      List.getElem?_eq_getElem (by omega : m.have.val < m.fixed.val.length),
      hh1, dns_message.ReadMessage.fixed_size, hne12, dns_message.ReadMessage.settle, fx1]
  · have hne4 : h1 ≠ 4#usize := fun h => by have := congrArg UScalar.val h; simp at this; omega
    simp [hfull, lift, ho1, core.option.Option.ok_or, Library.result_branch_ok, hs,
      Array.to_slice_mut, core.slice.Slice.get_mut, Slice.getElem?_Usize_eq,
      List.getElem?_eq_getElem (by omega : m.have.val < m.fixed.val.length),
      hh1, dns_message.ReadMessage.fixed_size, hne4, dns_message.ReadMessage.settle, fx1]
  · have hne10 : h1 ≠ 10#usize := fun h => by have := congrArg UScalar.val h; simp at this; omega
    simp [hfull, lift, ho1, core.option.Option.ok_or, Library.result_branch_ok, hs,
      Array.to_slice_mut, core.slice.Slice.get_mut, Slice.getElem?_Usize_eq,
      List.getElem?_eq_getElem (by omega : m.have.val < m.fixed.val.length),
      hh1, dns_message.ReadMessage.fixed_size, hne10, dns_message.ReadMessage.settle, fx1]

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
        simp [dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.full, hs, ho]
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
    rw [DnsData.runLoop, dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run_loop]
    rcases hst with ⟨hs, _⟩ | ⟨hs, _⟩ | ⟨hs, _⟩ <;> (
      simp [hfull, hget_rem, dns_message.ReadMessage.run_stage, hs, hrf, hget0, lift, hsat]
      rw [dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run_loop]
      simp; cases m; simp at hs; subst hs; rfl)
  | cons b ys ih =>
    intro m taken hst ho hh hmax hdrop htle
    have hlen_rem : (Slice.drop bytes taken).val.length = ys.length + 1 := by
      simp [Slice.drop, hdrop]
    have hfull : dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.full m = ok false := by
      rcases hst with ⟨hs, _⟩ | ⟨hs, _⟩ | ⟨hs, _⟩ <;>
        simp [dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.full, hs, ho]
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
    · rw [DnsData.runLoop, dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run_loop]
      rcases hst with ⟨hs, _⟩ | ⟨hs, _⟩ | ⟨hs, _⟩ <;> (
        simp [hfull, hget_rem, dns_message.ReadMessage.run_stage, hs, hrf, hget0, hbyte, lift]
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
    ⟨_, by simp only [dns_message.Message.parser, dns_message.NameScan.new, bind_ok]; rfl⟩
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
    simp only [dns_message.Message.parser, dns_message.NameScan.new, bind_ok, ok.injEq] at hp0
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
    simp [dns_message.ReadMessage.settle]
  have hrun : dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run p0 msg = ok (12#usize, p1) := by
    unfold dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run
    rw [dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run_loop]
    have hfull0 : dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.full p0 = ok false := by
      simp [dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.full, hp0_st, hp0_out]
    have hget0 := DnsData.get_from msg 0#usize (by simp)
    have hdrop0 : Slice.drop msg 0#usize = msg := by
      apply Slice.ext; simp [Slice.drop]
    rw [hdrop0] at hget0
    simp [hfull0, hget0, dns_message.ReadMessage.run_stage, hp0_st, hrf, lift, hsat12]
    exact DnsData.loop_out p1 msg 12#usize
      (.Ok (if 4 ≤ s'.val then .Last (.Header h) else .More (.Header h))) rfl
  refine ⟨p0, hp0, h, s', c, p1, hrun, hdh_msg, hid_msg, hc_map, by simpa [mMid, hp0_sec] using hs',
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, hrep0, rfl⟩

/-! ## `NameScan` preserves `start` -/

theorem nameScan_take_start (s : dns_message.NameScan) (b : U8)
    (r : core.result.Result dns_message.Octet dns_message.Error) (s' : dns_message.NameScan)
    (h : dns_message.NameScan.take s b = ok (r, s')) :
    s'.start = s.start := by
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
      · cases hc : s.compressed <;> (simp [hc] at h; rw [← h.2])
      · simp at h; rw [← h.2]
    | some high =>
      simp only [hptr, core.option.Option.take, lift, bind_ok] at h
      obtain ⟨i1, -, hi1⟩ := DnsNameRun.bind_ok_inv h
      split at hi1
      · simp only [ok.injEq, Prod.mk.injEq] at hi1; rw [← hi1.2]
      · split at hi1 <;> (simp only [ok.injEq, Prod.mk.injEq] at hi1; rw [← hi1.2])

theorem nameScan_record_start (s : dns_message.NameScan) (o : Usize)
    (B : Std.Array (U16 × U8) 128#usize) (r : core.result.Result Unit dns_message.Error)
    (s' : dns_message.NameScan) (B' : Std.Array (U16 × U8) 128#usize)
    (h : dns_message.NameScan.record s o B = ok (r, s', B')) :
    s'.start = s.start := by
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

theorem nameScan_octet_start (s : dns_message.NameScan) (b : U8)
    (L : Std.Array U8 16384#usize) (B : Std.Array (U16 × U8) 128#usize)
    (r : core.result.Result Bool dns_message.Error) (s' : dns_message.NameScan)
    (L' : Std.Array U8 16384#usize)
    (h : dns_message.NameScan.octet s b L B = ok (r, s', L')) :
    s'.start = s.start := by
  unfold dns_message.NameScan.octet at h
  obtain ⟨⟨r0, s1⟩, ht, h1⟩ := DnsNameRun.bind_ok_inv h
  have hc1 := nameScan_take_start s b r0 s1 ht
  obtain ⟨cf, -, hcf⟩ := DnsNameRun.bind_ok_inv h1
  cases cf with
  | Break res =>
    simp only at hcf
    obtain ⟨r1, -, hr1⟩ := DnsNameRun.bind_ok_inv hcf
    simp only [ok.injEq, Prod.mk.injEq] at hr1; rw [← hr1.2.1, hc1]
  | Continue val =>
    simp only at hcf
    cases val with
    | Payload | Tag =>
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
        simp only at h4
        by_cases hv : v1 = 0#u8
        · have h4' : ok (core.result.Result.Err dns_message.Error.Pointer, s1, L) = ok (r, s', L') := by
            simpa [hv] using h4
          simp only [ok.injEq, Prod.mk.injEq] at h4'; rw [← h4'.2.1, hc1]
        · have h4'' : (do let (r2, L1) ← s1.finish_name v1 L B; ok (r2, s1, L1)) = ok (r, s', L') := by
            simpa [hv] using h4
          obtain ⟨⟨r2, L1⟩, -, hr2⟩ := DnsNameRun.bind_ok_inv h4''
          have hr2' : ok (r2, s1, L1) = ok (r, s', L') := hr2
          simp only [ok.injEq, Prod.mk.injEq] at hr2'; rw [← hr2'.2.1, hc1]

theorem nameScan_byte_start (s : dns_message.NameScan) (b : U8) (o : Usize)
    (L : Std.Array U8 16384#usize) (B : Std.Array (U16 × U8) 128#usize)
    (s' : dns_message.NameScan) (L' : Std.Array U8 16384#usize) (B' : Std.Array (U16 × U8) 128#usize)
    (h : dns_message.NameScan.byte s b o L B = ok (s', L', B')) :
    s'.start = s.start := by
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
      have hc := nameScan_octet_start _ _ _ _ _ _ _ ho
      rw [← h3'.2.1]; exact hc
    | true =>
      simp only [↓reduceIte, lift, bind_ok] at ha1
      split at ha1
      · obtain ⟨⟨rr, sr, Br⟩, hrec, ha2⟩ := DnsNameRun.bind_ok_inv ha1
        have hcr := nameScan_record_start _ _ _ _ _ _ hrec
        obtain ⟨cf, -, hcf⟩ := DnsNameRun.bind_ok_inv ha2
        cases cf with
        | Break res =>
          simp only at hcf
          obtain ⟨r2, -, h3⟩ := DnsNameRun.bind_ok_inv hcf
          have h3' : ok (r2, sr, L, Br) = ok (r1, s1, L1, B1) := h3
          simp only [ok.injEq, Prod.mk.injEq] at h3'; rw [← h3'.2.1, hcr]
        | Continue _ =>
          simp only at hcf
          obtain ⟨⟨r2, s2, L2⟩, ho, h3⟩ := DnsNameRun.bind_ok_inv hcf
          have h3' : ok (r2, s2, L2, Br) = ok (r1, s1, L1, B1) := h3
          simp only [ok.injEq, Prod.mk.injEq] at h3'
          have hc := nameScan_octet_start _ _ _ _ _ _ _ ho
          rw [← h3'.2.1, hc, hcr]
      · obtain ⟨⟨r2, s2, L2⟩, ho, h3⟩ := DnsNameRun.bind_ok_inv ha1
        have h3' : ok (r2, s2, L2, B) = ok (r1, s1, L1, B1) := h3
        simp only [ok.injEq, Prod.mk.injEq] at h3'
        have hc := nameScan_octet_start _ _ _ _ _ _ _ ho
        rw [← h3'.2.1]; exact hc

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

/-! ## Question step (Section 0) -/

/-- One question step from `Stage.Name, section = 0, out = none, have = 0, opt_seen = false`. -/
theorem question_step (msg : Slice U8) (m : RM) (tbl : Dns.Table)
    (hrep : DnsRData.TableRep m.lengths tbl) (hprior : DnsRData.Prior tbl m.offset.val)
    (h12 : 12 ≤ m.offset.val) (hle : m.offset.val ≤ msg.val.length)
    (hmax : msg.val.length + 65600 ≤ Usize.max)
    (hs : m.stage = .Name) (hsec : m.section = 0#usize)
    (hcnt : m.counts.val[0]! ≠ 0#u16)
    (hscan : m.scan = ⟨.Ok false, m.offset, 0#u8, 0#u8, none, 0#usize, .Allowed⟩)
    (hhv : m.have = 0#usize) (hopt : m.opt_seen = false) (ho : m.out = none) :
    ∃ t m', dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run m (Slice.drop msg m.offset) =
        ok (t, m') ∧
      match Dns.decodeQuestion wire(msg.val) tbl m.offset.val with
      | .ok (q, e, tbl') =>
        m.offset.val + t.val = e ∧ e ≤ msg.val.length ∧
        DnsRData.TableRep m'.lengths tbl' ∧
        DnsRData.Prior tbl' e ∧
        m'.opt_seen = false ∧ m'.have = 0#usize ∧
        ∃ qev : dns_message.Question,
          qev.kind.val = q.qtype.val ∧ qev.class.val = q.qclass.val ∧
          qev.name.wire.start = m.offset ∧ qev.name.wire.end.val + 4 = e ∧
          DnsRData.Completed
            { m with lengths := m'.lengths, offset := DnsRData.mkUsize e } m' (.Question qev)
      | .error _ =>
        m'.opt_seen = false ∧ m'.section = 0#usize ∧
        ((∃ err, m'.out = some (.Err err) ∧ m'.stage = .Done) ∨
         (m'.out = none ∧ (m'.stage = .Name ∨ m'.stage = .Question) ∧
          m'.offset ≠ 0#usize ∧ m.offset.val + t.val = msg.val.length)) := by
  let rest := Slice.drop msg m.offset
  have hrest_val : rest.val = (msg.val.drop m.offset.val).take (msg.val.length - m.offset.val) := by
    simp [rest, Slice.drop]
  have hfull : dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.full m = ok false := by
    simp [dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.full, hs, ho]
  have hget0 : core.slice.Slice.get (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
      rest { start := 0#usize } = ok (some rest) := by
    have := DnsData.get_from rest 0#usize (by simp)
    have hd : Slice.drop rest 0#usize = rest := by apply Slice.ext; simp [Slice.drop]
    rwa [hd] at this
  -- Run `NameScan::run` on `rest` via `DnsName.name_field_gen` + `DnsNameRun.run_fold`.
  obtain ⟨st, hfold, hout⟩ := DnsName.name_field_gen msg.val m.offset msg.val.length .Allowed
    tbl m.lengths m.labels hrep hprior (le_refl _) (by omega)
  have hmax_rest : m.offset.val + rest.val.length ≤ Usize.max := by
    rw [hrest_val]; simp; omega
  obtain ⟨tn, hnr, hst_off, htn_le, hopen_all⟩ := DnsNameRun.run_fold _ rest m.offset
    m.lengths m.labels hmax_rest st (by rw [hrest_val]; exact hfold)
  have hnr' : dns_message.NameScan.run m.scan rest m.offset m.lengths m.labels =
      ok (tn, st.1, st.2.1, st.2.2.1) := by
    rw [hscan]; exact hnr
  have ho1_val : (core.num.Usize.saturating_add m.offset tn).val = m.offset.val + tn.val := by
    rw [core.num.Usize.saturating_add_val_eq, UScalar.max_USize_eq]
    have : rest.val.length = msg.val.length - m.offset.val := by rw [hrest_val]; simp
    exact Nat.min_eq_right (by omega)
  have hsat0_tn : core.num.Usize.saturating_add 0#usize tn = tn := by
    apply UScalar.eq_of_val_eq
    rw [core.num.Usize.saturating_add_val_eq, UScalar.max_USize_eq]; simp; scalar_tac
  -- Split on `Dns.decodeName wire(msg.val) tbl msg.val.length m.offset.val`.
  simp only [DnsName.tblRead, DnsName.extra, List.append_nil] at hout
  unfold Dns.decodeQuestion
  simp only [List.length_map]
  revert hout
  cases hdn : Dns.decodeName wire(msg.val) tbl msg.val.length m.offset.val with
  | error errN =>
    intro hne_ok
    simp only [Bind.bind, Except.bind]
    -- `st.1.result ≠ .Ok true`, so either `.Err e` or `.Ok false`.
    rcases hres : st.1.result with (_ | _) | e
    · -- Still open (`Ok false`): consumed all of `rest`, stays in `Stage.Name, out = none`.
      have htn_all : tn.val = rest.val.length := hopen_all hres
      have hrest_len : rest.val.length = msg.val.length - m.offset.val := by rw [hrest_val]; simp
      let m1 : RM := { m with
        lengths := st.2.1,
        offset := core.num.Usize.saturating_add m.offset tn,
        scan := st.1,
        labels := st.2.2.1 }
      have hrn : dns_message.ReadMessage.run_name m rest = ok (tn, m1) := by
        unfold dns_message.ReadMessage.run_name dns_message.ReadMessage.name_step
        simp [hnr', lift, hres, Library.result_branch_ok, dns_message.ReadMessage.settle, m1]
      refine ⟨tn, m1, ?_, hopt, hsec, Or.inr ⟨ho, Or.inl hs,
        fun h => by have := congrArg UScalar.val h; simp [m1, ho1_val] at this; omega, by omega⟩⟩
      change dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run m rest = ok (tn, m1)
      unfold dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run
      rw [dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run_loop]
      by_cases htn0 : tn = 0#usize
      · have hnil : rest.val = [] := by
          rw [← List.length_eq_zero_iff]; rw [htn0] at htn_all; simpa using htn_all.symm
        have hg0 : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice U8)
            rest 0#usize = ok none := by
          simp [core.slice.Slice.get, Slice.getElem?_Usize_eq, hnil]
        simp [hfull, hget0, dns_message.ReadMessage.run_stage, hs, hrn, htn0, hg0, lift]
        rw [htn0] at hsat0_tn; rw [hsat0_tn]
        rw [dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run_loop]; simp
      · have htn_val_nz : tn.val ≠ 0 := fun h => htn0 (UScalar.eq_of_val_eq h)
        have hget_end : core.slice.Slice.get (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
            rest { start := tn } = ok (some (Slice.drop rest tn)) :=
          DnsData.get_from rest tn htn_le
        have hdrop_nil : (Slice.drop rest tn).val = [] := by
          simp [Slice.drop, htn_all]
        have hg0 : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice U8)
            (Slice.drop rest tn) 0#usize = ok none := by
          simp [core.slice.Slice.get, Slice.getElem?_Usize_eq, hdrop_nil]
        have hnr0 : dns_message.NameScan.run m1.scan (Slice.drop rest tn) m1.offset m1.lengths m1.labels =
            ok (0#usize, m1.scan, m1.lengths, m1.labels) := by
          rw [dns_message.NameScan.run, dns_message.NameScan.run_loop]
          simp [m1, hres, hg0]; cases hst1 : st.1; rw [hst1] at hres; simp at hres; subst hres; rfl
        have hsat_o1 : core.num.Usize.saturating_add m1.offset 0#usize = m1.offset := by
          apply UScalar.eq_of_val_eq
          rw [core.num.Usize.saturating_add_val_eq, UScalar.max_USize_eq]; simp; scalar_tac
        have hrn0 : dns_message.ReadMessage.run_name m1 (Slice.drop rest tn) = ok (0#usize, m1) := by
          unfold dns_message.ReadMessage.run_name dns_message.ReadMessage.name_step
          simp [hnr0, lift, hsat_o1, m1, hres, Library.result_branch_ok, dns_message.ReadMessage.settle]
        have hfull1 : dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.full m1 = ok false := by
          simp [dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.full, m1, hs, ho]
        have hsat_tn0 : core.num.Usize.saturating_add tn 0#usize = tn := by
          apply UScalar.eq_of_val_eq
          rw [core.num.Usize.saturating_add_val_eq, UScalar.max_USize_eq]; simp; scalar_tac
        have htn_ne0 : (tn != 0#usize) = true := by simp [htn0]
        have hm1_st : m1.stage = .Name := hs
        simp [hfull, hget0, dns_message.ReadMessage.run_stage, hs, hrn, htn0, htn_val_nz, htn_ne0, lift, hsat0_tn]
        rw [dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run_loop]
        simp [hfull1, hget_end, dns_message.ReadMessage.run_stage, hm1_st, hrn0, hg0, lift, hsat_tn0]
        rw [dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run_loop]; simp
    · exact absurd hres hne_ok
    · -- Name error (`Err e`): settles to `Stage.Done, out = some (.Err e)`.
      let m1 : RM := { m with
        lengths := st.2.1,
        offset := core.num.Usize.saturating_add m.offset tn,
        stage := .Done,
        scan := st.1,
        labels := st.2.2.1,
        out := some (.Err e) }
      have hrn : dns_message.ReadMessage.run_name m rest = ok (tn, m1) := by
        unfold dns_message.ReadMessage.run_name dns_message.ReadMessage.name_step
        simp [hnr', lift, hres, Library.result_branch_err,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          dns_message.ReadMessage.settle, m1]
      have htn_pos : 0 < tn.val := by
        have hlt_off := (DnsRData.nameScan_fold_props rest.val _ st hmax_rest (by rw [hrest_val]; exact hfold)).2.2 rfl
          (by intro hnil; rw [← hrest_val, hnil] at hfold; simp only [List.foldlM_nil, pure, ok.injEq] at hfold; rw [← hfold] at hres; simp at hres)
        simp only at hlt_off; omega
      have htn_val_nz : tn.val ≠ 0 := by omega
      have htn_ne0 : tn != 0#usize := by
        simp only [bne_iff_ne, ne_eq]; intro h; rw [h] at htn_pos; simp at htn_pos
      refine ⟨tn, m1, ?_, hopt, hsec, Or.inl ⟨e, rfl, rfl⟩⟩
      change dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run m rest = ok (tn, m1)
      unfold dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run
      rw [dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run_loop]
      simp [hfull, hget0, dns_message.ReadMessage.run_stage, hs, hrn, htn_ne0, htn_val_nz, lift, hsat0_tn]
      exact DnsData.loop_out m1 rest tn (.Err e) rfl
  | ok rdn =>
    obtain ⟨qname, eN, tbl'⟩ := rdn
    rintro ⟨hres, heN, hrep'⟩
    have hbounds := DnsRData.decodeName_bounds wire(msg.val) tbl msg.val.length m.offset.val h12 hprior qname eN tbl' hdn
    have htn_eq : m.offset.val + tn.val = eN := by omega
    have htn_pos : 0 < tn.val := by omega
    have htn_val_nz : tn.val ≠ 0 := by omega
    have htn_ne0 : tn != 0#usize := by
      simp only [bne_iff_ne, ne_eq]; intro h; rw [h] at htn_pos; simp at htn_pos
    let oN := core.num.Usize.saturating_add m.offset tn
    have hoN_val : oN.val = eN := by rw [ho1_val, htn_eq]
    have hscan_start : st.1.start = m.offset :=
      nameScan_fold_start _ _ st (by rw [← hrest_val]; exact hmax_rest) hfold
    let mQ : RM := { m with
      lengths := st.2.1,
      offset := oN,
      stage := .Question,
      «name» := { wire := { start := st.1.start, «end» := oN } },
      scan := st.1,
      labels := st.2.2.1 }
    have hrn : dns_message.ReadMessage.run_name m rest = ok (tn, mQ) := by
      unfold dns_message.ReadMessage.run_name dns_message.ReadMessage.name_step
      simp [hnr', lift, hres, Library.result_branch_ok, hsec, dns_message.ReadMessage.settle, mQ, oN]
    have hstep1 : dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run m rest =
        DnsData.runLoop mQ rest tn true := by
      unfold dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run
      rw [dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run_loop]
      simp [hfull, hget0, dns_message.ReadMessage.run_stage, hs, hrn, htn_ne0, htn_val_nz, lift, hsat0_tn,
        DnsData.runLoop]
    have hdropQ : rest.val.drop tn.val = msg.val.drop eN := by
      simp [rest, Slice.drop, List.drop_drop, htn_eq]
    -- Now check whether 4 bytes remain after `eN` for QTYPE and QCLASS.
    by_cases h4 : eN + 4 > msg.val.length
    · simp only [Bind.bind, Except.bind, h4, ↓reduceIte, throw, throwThe, MonadExceptOf.throw]
      obtain ⟨tf, of, hf, fxf, htfv, hofv, -, -, -, hloopQ⟩ :=
        fixed_short_loop rest 4 (msg.val.drop eN) mQ tn (Or.inr (Or.inl ⟨rfl, rfl⟩)) ho
          (by simp [mQ, hhv]; omega) (by simp [mQ, hoN_val]; omega) hdropQ htn_le
      refine ⟨tf, { mQ with offset := of, fixed := fxf, «have» := hf },
        by rw [hstep1, hloopQ], hopt, hsec, Or.inr ⟨ho, Or.inr rfl,
          fun h => by have := congrArg UScalar.val h; simp [mQ, hoN_val] at hofv; simp at this; omega,
          by simp [htfv, htn_eq]; omega⟩⟩
    · simp only [Bind.bind, Except.bind, h4, ↓reduceIte, pure, Except.pure]
      have h4le : eN + 4 ≤ msg.val.length := by omega
      have hfullQ : dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.full mQ = ok false := by
        simp [dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.full, mQ, ho]
      have hget_remQ := DnsData.get_from rest tn htn_le
      have hremQ_val : (Slice.drop rest tn).val = msg.val.drop eN := by simpa [Slice.drop] using hdropQ
      obtain ⟨fx4, hget_fx4, hfx4_val⟩ := DnsData.get_to (Slice.drop rest tn) 4#usize
        (by rw [hremQ_val]; simp; omega)
      have hfx4_eq : fx4.val = (msg.val.drop eN).take 4 := by rw [hfx4_val, hremQ_val]; rfl
      have hfx4_len : fx4.length = 4 := by simp [Slice.length, hfx4_eq]; omega
      have hfx4_at : ∀ i < 4, fx4.val[i]! = msg.val[eN + i]! := by
        intro i hi; rw [hfx4_eq, List.getElem!_eq_getElem?_getD, List.getElem?_take,
          ite_eq_left hi, List.getElem?_drop, List.getElem!_eq_getElem?_getD]
      have hlt0 : (0#usize).val < fx4.val.length := by rw [hfx4_eq]; simp; omega
      have hlt1 : (1#usize).val < fx4.val.length := by rw [hfx4_eq]; simp; omega
      obtain ⟨a1, ha1, _⟩ := Library.ok_of_spec (Array.update_spec mQ.fixed 0#usize (fx4.val[0]'hlt0) (by simp))
      obtain ⟨a2, ha2, _⟩ := Library.ok_of_spec (Array.update_spec a1 1#usize (fx4.val[1]'hlt1) (by simp))
      let oEnd := core.num.Usize.saturating_add oN 4#usize
      have hoEnd_val : oEnd.val = eN + 4 := by
        rw [core.num.Usize.saturating_add_val_eq, UScalar.max_USize_eq, hoN_val]; simp; omega
      let b0 := msg.val[eN]!
      let b1 := msg.val[eN + 1]!
      let b2 := msg.val[eN + 2]!
      let b3 := msg.val[eN + 3]!
      let qkind := core.num.U16.from_be_bytes (Array.make 2#usize [b0, b1])
      let qcls := core.num.U16.from_be_bytes (Array.make 2#usize [b2, b3])
      let qev : dns_message.Question := { «name» := mQ.name, kind := qkind, «class» := qcls }
      have hqkind_v : qkind.val = Dns.be16 wire(msg.val) eN := by
        rw [Pz.be16_val, DnsFraming.be16_at msg.val eN (by omega)]
      have hqcls_v : qcls.val = Dns.be16 wire(msg.val) (eN + 2) := by
        rw [Pz.be16_val, DnsFraming.be16_at msg.val (eN + 2) (by omega)]
      have hsplit4 : ∃ (arr4 : Std.Array U8 4#usize) (rest4 : Slice U8),
          fictionet_pz.split 4#usize fx4 = ok (some (arr4, rest4)) ∧
          arr4.val = [b0, b1, b2, b3] := by
        rw [Pz.split_eq, dite_eq_right (by simp [hfx4_len])]
        refine ⟨_, _, rfl, ?_⟩
        rw [Pz.headOf_val, hfx4_eq, List.take_take, show (4#usize : Usize).val = 4 by rfl, Nat.min_self]
        have h0 : eN < msg.val.length := by omega
        have h1 : eN + 1 < msg.val.length := by omega
        have h2 : eN + 2 < msg.val.length := by omega
        have h3 : eN + 3 < msg.val.length := by omega
        rw [List.drop_eq_getElem_cons h0, List.take_succ_cons,
            List.drop_eq_getElem_cons h1, List.take_succ_cons,
            List.drop_eq_getElem_cons h2, List.take_succ_cons,
            List.drop_eq_getElem_cons h3, List.take_succ_cons, List.take_zero]
        simp only [b0, b1, b2, b3, List.getElem!_eq_getElem?_getD,
          List.getElem?_eq_getElem h0, List.getElem?_eq_getElem h1,
          List.getElem?_eq_getElem h2, List.getElem?_eq_getElem h3, Option.getD_some]
      obtain ⟨arr4, rest4, hsp4, harr4⟩ := hsplit4
      have hidx : ∀ (i : Usize) (v : U8), arr4.val[i.val]? = some v →
          Array.index_usize arr4 i = ok v := by
        intro i v hi
        have hlt : i.val < arr4.val.length := by
          cases h : arr4.val[i.val]? <;> simp [h] at hi
          exact (List.getElem?_eq_some_iff.mp h).1
        obtain ⟨x, hx, hxv⟩ := Library.ok_of_spec (Array.index_usize_spec arr4 i (by simpa using hlt))
        rw [hx]; congr 1
        have := List.getElem?_eq_getElem hlt
        rw [hi] at this; simp at this; rw [hxv, this]
      have hi0 : Array.index_usize arr4 0#usize = ok b0 := hidx 0#usize b0 (by rw [harr4]; rfl)
      have hi1 : Array.index_usize arr4 1#usize = ok b1 := hidx 1#usize b1 (by rw [harr4]; rfl)
      have hi2 : Array.index_usize arr4 2#usize = ok b2 := hidx 2#usize b2 (by rw [harr4]; rfl)
      have hi3 : Array.index_usize arr4 3#usize = ok b3 := hidx 3#usize b3 (by rw [harr4]; rfl)
      let mPre : RM := { mQ with offset := oEnd, fixed := a2, «have» := 4#usize }
      obtain ⟨mFin, hcomp_call, hcomp⟩ := DnsRData.complete_spec mPre (.Question qev)
        (by simp [mPre, mQ, hsec]) (by simpa [mPre, mQ, hsec] using hcnt)
      have hrfQ : dns_message.ReadMessage.run_fixed mQ (Slice.drop rest tn) = ok (4#usize, mFin) := by
        unfold dns_message.ReadMessage.run_fixed
        simp only [dns_message.ReadMessage.fixed_size, mQ, hhv, bne_self_eq_false,
          Bool.false_eq_true, ↓reduceIte, hget_fx4, bind_ok]
        have ha1' : Array.update m.fixed 0#usize (fx4.val[0]'hlt0) = ok a1 := ha1
        simp only [core.slice.Slice.get, Slice.getElem?_Usize_eq, List.getElem?_eq_getElem hlt0,
          List.getElem?_eq_getElem hlt1, lift, bind_ok]
        unfold dns_message.ReadMessage.fixed_done
        simp [ha1', ha2, hsp4, hi0, hi1, hi2, hi3, lift]
        change (do
          let (result, self1) ← dns_message.ReadMessage.complete mPre (.Question qev)
          let self2 ← dns_message.ReadMessage.settle self1 result
          ok (4#usize, self2)) = ok (4#usize, mFin)
        rw [hcomp_call, bind_ok]; simp [dns_message.ReadMessage.settle]
      let tkF := core.num.Usize.saturating_add tn 4#usize
      have htkF_val : tkF.val = tn.val + 4 := by
        rw [core.num.Usize.saturating_add_val_eq, UScalar.max_USize_eq]; simp; omega
      obtain ⟨z, s', hz, hc', hs', hsec', hst', hl', ho', hsc', hhv', hopt', hout'⟩ := hcomp
      have hrunF : DnsData.runLoop mQ rest tn true = ok (tkF, mFin) := by
        rw [DnsData.runLoop, dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run_loop]
        simp [hfullQ, hget_remQ, dns_message.ReadMessage.run_stage, mQ, hrfQ, lift, tkF]
        exact DnsData.loop_out mFin rest tkF _ hout'
      have hmkE : oEnd = DnsRData.mkUsize (eN + 4) :=
        UScalar.eq_of_val_eq (by rw [hoEnd_val, DnsRData.mkUsize_val _ (by omega)])
      have hcomp' : DnsRData.Completed { m with lengths := mFin.lengths, offset := DnsRData.mkUsize (eN + 4) }
          mFin (.Question qev) :=
        ⟨z, s', hz, hc', hs', hsec', hst', rfl, by simp [ho', mPre, hmkE],
          by simp [hsc', mPre, hmkE], hhv', hopt', hout'⟩
      refine ⟨tkF, mFin, by rw [hstep1, hrunF], by omega, h4le,
        by rw [hl']; exact hrep',
        fun p hp => by have := hbounds.2.2 p hp; omega,
        by rw [hopt']; exact hopt,
        hhv',
        qev, ?_, ?_, ?_, ?_, hcomp'⟩
      · simp [qev, hqkind_v, Dns.bits]
        have : Dns.be16 wire(msg.val) eN < 2 ^ 16 := by
          rw [← hqkind_v]; scalar_tac
        omega
      · simp [qev, hqcls_v, Dns.bits]
        have : Dns.be16 wire(msg.val) (eN + 2) < 2 ^ 16 := by
          rw [← hqcls_v]; scalar_tac
        omega
      · simp [qev, mQ, hscan_start]
      · simp [qev, mQ, hoN_val]

/-! ## Record step (Sections 1, 2, 3) -/

theorem decodeRData_not_opt_err (M : Dns.Bytes) (opq : Bool) (tbl : Dns.Table)
    (fmt : Dns.RDataFormat) (s e : Nat) (err : Dns.DecodeError)
    (h : Dns.decodeRData M opq tbl fmt s e = .error err) :
    err.isOptProblem = false := by
  have hdn : ∀ t l p err', Dns.decodeName M t l p = .error err' → err'.isOptProblem = false := by
    intro t l p err' hd
    have hrl : ∀ n p' err'', l - p' = n → Dns.readLabels M t l p' = .error err'' → err''.isOptProblem = false := by
      intro n; induction n using Nat.strong_induction_on with
      | _ n ih =>
      intro p' err'' hn hr
      by_cases hlt : p' < l
      · generalize hb : Dns.octet M p' = b
        by_cases h0 : b = 0
        · rw [DnsName.rl_root M t l p' hlt (by rw [hb, h0])] at hr; cases hr
        · by_cases h64 : b < 64
          · rw [DnsName.rl_label M t l p' b hlt hb h0 h64] at hr
            by_cases hfit : p' + 1 + b ≤ l
            · rw [ite_eq_left hfit] at hr
              cases hr2 : Dns.readLabels M t l (p' + 1 + b) with
              | ok _ => rw [hr2] at hr; simp [Bind.bind, Except.bind, pure, Except.pure] at hr
              | error e2 =>
                rw [hr2] at hr; simp [Bind.bind, Except.bind] at hr; subst hr
                exact ih (l - (p' + 1 + b)) (by omega) (p' + 1 + b) e2 rfl hr2
            · rw [ite_eq_right hfit] at hr; cases hr; rfl
          · by_cases h192 : 192 ≤ b
            · rw [DnsName.rl_ptr M t l p' b hlt hb h192] at hr
              by_cases hfit : p' + 2 ≤ l
              · rw [ite_eq_left hfit] at hr
                cases hlu : List.lookup ((b - 192) * 256 + Dns.octet M (p' + 1)) t with
                | none => rw [hlu] at hr; cases hr; rfl
                | some _ => rw [hlu] at hr; cases hr
              · rw [ite_eq_right hfit] at hr; cases hr; rfl
            · obtain ⟨e0, he0⟩ := DnsName.rl_ext M t l p' b hlt hb (by omega) (by omega)
              rw [he0] at hr; cases hr
              unfold Dns.readLabels at he0
              simp only [hlt, ↓reduceDIte, hb, h0, show ¬ b < 64 by omega, show ¬ 192 ≤ b by omega,
                ↓reduceIte, throw, throwThe, MonadExceptOf.throw] at he0
              split_ifs at he0 <;> (cases he0; rfl)
      · rw [Dns.readLabels] at hr; simp [hlt, throw, throwThe, MonadExceptOf.throw] at hr; subst hr; rfl
    rw [DnsName.decodeName_eq] at hd
    cases hr : Dns.readLabels M t l p with
    | error e0 => rw [hr] at hd; simp [Bind.bind, Except.bind] at hd; subst hd; exact hrl _ p e0 rfl hr
    | ok r =>
      rw [hr] at hd; simp [Bind.bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hd
      split_ifs at hd; cases hd; rfl
  have hcs : ∀ l p err', Dns.decodeCharString M l p = .error err' → err'.isOptProblem = false := by
    intro l p err' hc; unfold Dns.decodeCharString at hc
    split_ifs at hc; cases hc; rfl
  have hcss : ∀ n p err', e - p = n → Dns.decodeCharStrings M e p = .error err' → err'.isOptProblem = false := by
    intro n; induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro p err' hn hc
    rw [Dns.decodeCharStrings] at hc
    by_cases hpe : p < e
    · rw [dite_eq_left hpe] at hc
      by_cases hfit : p + 1 + Dns.octet M p ≤ e
      · rw [ite_eq_left hfit] at hc
        cases hc2 : Dns.decodeCharStrings M e (p + 1 + Dns.octet M p) with
        | ok _ => rw [hc2] at hc; cases hc
        | error e2 =>
          rw [hc2] at hc; simp only [Except.error.injEq] at hc; subst hc
          exact ih (e - (p + 1 + Dns.octet M p)) (by omega) _ e2 rfl hc2
      · rw [ite_eq_right hfit] at hc; cases hc; rfl
    · rw [dite_eq_right hpe] at hc; cases hc
  have hdn_n : ∀ comp k p t err', Dns.decodeRDataNames M comp e k p t = .error err' → err'.isOptProblem = false := by
    intro comp k; induction k with
    | zero => intro p t err' h'; simp [Dns.decodeRDataNames, pure, Except.pure] at h'
    | succ k ih =>
      intro p t err' h'
      simp only [Dns.decodeRDataNames, Bind.bind, Except.bind] at h'
      cases h1 : Dns.decodeName M (if comp then t else []) e p with
      | error e1 => rw [h1] at h'; simp at h'; subst h'; exact hdn _ e p e1 h1
      | ok r1 =>
        obtain ⟨_, p1, t1⟩ := r1
        rw [h1] at h'; simp only at h'
        cases h2 : Dns.decodeRDataNames M comp e k p1 (if comp then t1 else t1 ++ t) with
        | ok _ => rw [h2] at h'; simp [pure, Except.pure] at h'
        | error e2 => rw [h2] at h'; simp at h'; subst h'; exact ih _ _ e2 h2
  have hext_lay : ∀ err', Dns.extensionLayout M fmt s e = .error err' → err'.isOptProblem = false := by
    intro err' hlay
    unfold Dns.extensionLayout at hlay
    cases fmt with
    | caa | a6 =>
      simp only [Bind.bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hlay
      split_ifs at hlay; cases hlay; rfl
    | naptr =>
      simp only [Bind.bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hlay
      split_ifs at hlay
      · cases hlay; rfl
      · cases h1 : Dns.decodeCharString M e (s + 4) with
        | error e1 => rw [h1] at hlay; simp at hlay; subst hlay; exact hcs e (s + 4) e1 h1
        | ok r1 =>
          rw [h1] at hlay; simp only at hlay
          cases h2 : Dns.decodeCharString M e r1.2 with
          | error e2 => rw [h2] at hlay; simp at hlay; subst hlay; exact hcs e r1.2 e2 h2
          | ok r2 =>
            rw [h2] at hlay; simp only at hlay
            cases h3 : Dns.decodeCharString M e r2.2 with
            | error e3 => rw [h3] at hlay; simp at hlay; subst hlay; exact hcs e r2.2 e3 h3
            | ok _ => rw [h3] at hlay; simp at hlay
    | _ =>
      simp only [pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hlay
      cases hlay <;> rfl
  have hext : ∀ leg err', Dns.decodeExtension M leg tbl fmt s e = .error err' → err'.isOptProblem = false := by
    intro leg err' he
    unfold Dns.decodeExtension at he
    cases hlay : Dns.extensionLayout M fmt s e with
    | error e0 =>
      rw [hlay] at he; simp [Bind.bind, Except.bind] at he; subst he
      exact hext_lay e0 hlay
    | ok lay =>
      obtain ⟨pref, ncnt⟩ := lay
      rw [hlay] at he
      simp only [Bind.bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at he
      by_cases hgt : s + pref > e
      · rw [ite_eq_left hgt] at he; cases he; rfl
      · rw [ite_eq_right hgt] at he
        cases h1 : Dns.decodeRDataNames M (leg && fmt.legacy) e ncnt (s + pref) tbl with
        | error e1 => rw [h1] at he; simp at he; subst he; exact hdn_n _ _ _ _ e1 h1
        | ok r1 =>
          rw [h1] at he; simp only at he
          cases fmt <;> (
            simp only [Dns.expectEnd, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at he
            repeat split_ifs at he
            all_goals (try (cases he; try rfl)))
  cases fmt with
  | a | aaaa | wks =>
    simp only [Dns.decodeRData, Dns.expectEnd, Bind.bind, Except.bind, pure, Except.pure,
      throw, throwThe, MonadExceptOf.throw] at h
    split_ifs at h; cases h; rfl
  | null | unknown =>
    simp [Dns.decodeRData, pure, Except.pure] at h
  | ns | md | mf | cname | mb | mg | mr | ptr =>
    simp only [Dns.decodeRData, Bind.bind, Except.bind] at h
    cases h1 : Dns.decodeName M tbl e s with
    | error e1 => rw [h1] at h; simp at h; subst h; exact hdn _ e s e1 h1
    | ok r1 =>
      rw [h1] at h; simp [Dns.expectEnd, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
      split_ifs at h; cases h; rfl
  | mx =>
    simp only [Dns.decodeRData, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
    split_ifs at h
    · cases h; rfl
    · cases h1 : Dns.decodeName M tbl e (s + 2) with
      | error e1 => rw [h1] at h; simp at h; subst h; exact hdn _ e (s + 2) e1 h1
      | ok r1 =>
        rw [h1] at h; simp [Dns.expectEnd, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
        split_ifs at h; cases h; rfl
  | minfo =>
    simp only [Dns.decodeRData, Bind.bind, Except.bind] at h
    cases h1 : Dns.decodeName M tbl e s with
    | error e1 => rw [h1] at h; simp at h; subst h; exact hdn _ e s e1 h1
    | ok r1 =>
      obtain ⟨_, p1, t1⟩ := r1
      rw [h1] at h; simp only at h
      cases h2 : Dns.decodeName M t1 e p1 with
      | error e2 => rw [h2] at h; simp at h; subst h; exact hdn _ e p1 e2 h2
      | ok r2 =>
        rw [h2] at h; simp [Dns.expectEnd, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
        split_ifs at h; cases h; rfl
  | soa =>
    simp only [Dns.decodeRData, Bind.bind, Except.bind] at h
    cases h1 : Dns.decodeName M tbl e s with
    | error e1 => rw [h1] at h; simp at h; subst h; exact hdn _ e s e1 h1
    | ok r1 =>
      obtain ⟨_, p1, t1⟩ := r1
      rw [h1] at h; simp only at h
      cases h2 : Dns.decodeName M t1 e p1 with
      | error e2 => rw [h2] at h; simp at h; subst h; exact hdn _ e p1 e2 h2
      | ok r2 =>
        rw [h2] at h; simp [Dns.expectEnd, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
        split_ifs at h; cases h; rfl
  | hinfo =>
    simp only [Dns.decodeRData, Bind.bind, Except.bind] at h
    cases h1 : Dns.decodeCharString M e s with
    | error e1 => rw [h1] at h; simp at h; subst h; exact hcs e s e1 h1
    | ok r1 =>
      obtain ⟨_, p1⟩ := r1
      rw [h1] at h; simp only at h
      cases h2 : Dns.decodeCharString M e p1 with
      | error e2 => rw [h2] at h; simp at h; subst h; exact hcs e p1 e2 h2
      | ok r2 =>
        rw [h2] at h; simp [Dns.expectEnd, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
        split_ifs at h; cases h; rfl
  | txt =>
    simp only [Dns.decodeRData, Bind.bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
    split_ifs at h
    · cases h; rfl
    · cases h1 : Dns.decodeCharStrings M e s with
      | ok _ => rw [h1] at h; simp at h
      | error e1 => rw [h1] at h; simp at h; subst h; exact hcss (e - s) s e1 rfl h1
  | _ => exact hext _ err h

theorem decodeRData_prior (M : Dns.Bytes) (opq : Bool) (tbl : Dns.Table)
    (fmt : Dns.RDataFormat) (s e : Nat) (h12 : 12 ≤ s) (hle_se : s ≤ e)
    (hprior : DnsRData.Prior tbl s)
    (rd : Dns.RData) (tbl' : Dns.Table)
    (h : Dns.decodeRData M opq tbl fmt s e = .ok (rd, tbl')) :
    DnsRData.Prior tbl' e := by
  have hdn_n : ∀ comp k p t ns q t', 12 ≤ p → p ≤ e → DnsRData.Prior t p →
      Dns.decodeRDataNames M comp e k p t = .ok (ns, q, t') →
      p ≤ q ∧ q ≤ e ∧ DnsRData.Prior t' q := by
    intro comp k; induction k with
    | zero =>
      intro p t ns q t' _ hpe hpr h'
      simp [Dns.decodeRDataNames, pure, Except.pure] at h'
      obtain ⟨-, rfl, rfl⟩ := h'
      exact ⟨le_refl _, hpe, hpr⟩
    | succ k ih =>
      intro p t ns q t' h12p _ hpr h'
      simp only [Dns.decodeRDataNames, Bind.bind, Except.bind] at h'
      cases h1 : Dns.decodeName M (if comp then t else []) e p with
      | error _ => rw [h1] at h'; simp at h'
      | ok r1 =>
        obtain ⟨n1, p1, t1⟩ := r1
        rw [h1] at h'; simp only at h'
        have hb1 := DnsRData.decodeName_bounds M (if comp then t else []) e p h12p
          (fun x hx => by cases comp <;> simp at hx; exact hpr x hx) n1 p1 t1 h1
        have hpr1 : DnsRData.Prior (if comp then t1 else t1 ++ t) p1 := by
          intro x hx; cases comp with
          | true => exact hb1.2.2 x hx
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, List.mem_append] at hx
            rcases hx with hx | hx
            · exact hb1.2.2 x hx
            · have := hpr x hx; omega
        cases h2 : Dns.decodeRDataNames M comp e k p1 (if comp then t1 else t1 ++ t) with
        | error _ => rw [h2] at h'; simp at h'
        | ok r2 =>
          obtain ⟨ns2, q2, t2⟩ := r2
          rw [h2] at h'; simp [pure, Except.pure] at h'
          obtain ⟨-, rfl, rfl⟩ := h'
          have hb2 := ih p1 (if comp then t1 else t1 ++ t) ns2 q2 t2 (by omega) hb1.2.1 hpr1 h2
          exact ⟨by omega, hb2.2.1, hb2.2.2⟩
  have hext_prior : ∀ leg, Dns.decodeExtension M leg tbl fmt s e = .ok (rd, tbl') →
      DnsRData.Prior tbl' e := by
    intro leg he
    unfold Dns.decodeExtension at he
    cases hlay : Dns.extensionLayout M fmt s e with
    | error _ => rw [hlay] at he; simp [Bind.bind, Except.bind] at he
    | ok lay =>
      obtain ⟨pref, ncnt⟩ := lay
      rw [hlay] at he
      simp only [Bind.bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at he
      by_cases hgt : s + pref > e
      · rw [ite_eq_left hgt] at he; cases he
      · rw [ite_eq_right hgt] at he
        cases h1 : Dns.decodeRDataNames M (leg && fmt.legacy) e ncnt (s + pref) tbl with
        | error _ => rw [h1] at he; simp at he
        | ok r1 =>
          obtain ⟨ns, q, t1⟩ := r1
          rw [h1] at he; simp only at he
          have htbl : t1 = tbl' := by
            cases fmt <;> (
              simp only [Dns.expectEnd, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at he
              repeat split_ifs at he
              all_goals first | rfl | (cases he; rfl))
          subst htbl
          have hb := hdn_n (leg && fmt.legacy) ncnt (s + pref) tbl ns q t1
            (by omega) (by omega) (fun p hp => by have := hprior p hp; omega) h1
          exact fun p hp => by have := hb.2.2 p hp; omega
  cases fmt with
  | a =>
    simp only [Dns.decodeRData, Dns.expectEnd, Bind.bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
    by_cases he4 : s + 4 = e
    · rw [ite_eq_left he4] at h; simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h; exact fun p hp => by have := hprior p hp; omega
    · rw [ite_eq_right he4] at h; cases h
  | aaaa =>
    simp only [Dns.decodeRData, Dns.expectEnd, Bind.bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
    by_cases he16 : s + 16 = e
    · rw [ite_eq_left he16] at h; simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h; exact fun p hp => by have := hprior p hp; omega
    · rw [ite_eq_right he16] at h; cases h
  | wks =>
    simp only [Dns.decodeRData, Bind.bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
    by_cases he5 : s + 5 > e
    · rw [ite_eq_left he5] at h; cases h
    · rw [ite_eq_right he5] at h; simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h; exact fun p hp => by have := hprior p hp; omega
  | null | unknown =>
    simp only [Dns.decodeRData, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h; exact fun p hp => by have := hprior p hp; omega
  | hinfo =>
    simp only [Dns.decodeRData, Bind.bind, Except.bind] at h
    cases h1 : Dns.decodeCharString M e s with
    | error _ => rw [h1] at h; simp at h
    | ok r1 =>
      rw [h1] at h; simp only at h
      cases h2 : Dns.decodeCharString M e r1.2 with
      | error _ => rw [h2] at h; simp at h
      | ok r2 =>
        rw [h2] at h
        simp only [Dns.expectEnd, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
        by_cases hpe : r2.2 = e
        · rw [ite_eq_left hpe] at h; simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨-, rfl⟩ := h; exact fun p hp => by have := hprior p hp; omega
        · rw [ite_eq_right hpe] at h; cases h
  | txt =>
    simp only [Dns.decodeRData, Bind.bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
    by_cases hse : s = e
    · rw [ite_eq_left hse] at h; cases h
    · rw [ite_eq_right hse] at h
      cases h1 : Dns.decodeCharStrings M e s with
      | error _ => rw [h1] at h; simp at h
      | ok r1 =>
        rw [h1] at h; simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h; exact fun p hp => by have := hprior p hp; omega
  | ns | md | mf | cname | mb | mg | mr | ptr =>
    simp only [Dns.decodeRData, Bind.bind, Except.bind] at h
    cases h1 : Dns.decodeName M tbl e s with
    | error _ => rw [h1] at h; simp at h
    | ok r1 =>
      obtain ⟨n1, p1, t1⟩ := r1
      rw [h1] at h
      simp only [Dns.expectEnd, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
      by_cases hpe : p1 = e
      · rw [ite_eq_left hpe] at h; simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        rw [← hpe]; exact (DnsRData.decodeName_bounds M tbl e s h12 hprior n1 p1 t1 h1).2.2
      · rw [ite_eq_right hpe] at h; cases h
  | mx =>
    simp only [Dns.decodeRData, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
    by_cases hs2 : s + 2 > e
    · rw [ite_eq_left hs2] at h; cases h
    · rw [ite_eq_right hs2] at h
      cases h1 : Dns.decodeName M tbl e (s + 2) with
      | error _ => rw [h1] at h; simp at h
      | ok r1 =>
        obtain ⟨n1, p1, t1⟩ := r1
        rw [h1] at h
        simp only [Dns.expectEnd, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
        by_cases hpe : p1 = e
        · rw [ite_eq_left hpe] at h; simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨-, rfl⟩ := h
          rw [← hpe]
          exact (DnsRData.decodeName_bounds M tbl e (s + 2) (by omega)
            (fun p hp => by have := hprior p hp; omega) n1 p1 t1 h1).2.2
        · rw [ite_eq_right hpe] at h; cases h
  | minfo =>
    simp only [Dns.decodeRData, Bind.bind, Except.bind] at h
    cases h1 : Dns.decodeName M tbl e s with
    | error _ => rw [h1] at h; simp at h
    | ok r1 =>
      obtain ⟨n1, p1, t1⟩ := r1
      rw [h1] at h; simp only at h
      have hb1 := DnsRData.decodeName_bounds M tbl e s h12 hprior n1 p1 t1 h1
      cases h2 : Dns.decodeName M t1 e p1 with
      | error _ => rw [h2] at h; simp at h
      | ok r2 =>
        obtain ⟨n2, p2, t2⟩ := r2
        rw [h2] at h
        simp only [Dns.expectEnd, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
        by_cases hpe : p2 = e
        · rw [ite_eq_left hpe] at h; simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨-, rfl⟩ := h
          rw [← hpe]
          exact (DnsRData.decodeName_bounds M t1 e p1 (by omega) hb1.2.2 n2 p2 t2 h2).2.2
        · rw [ite_eq_right hpe] at h; cases h
  | soa =>
    simp only [Dns.decodeRData, Bind.bind, Except.bind] at h
    cases h1 : Dns.decodeName M tbl e s with
    | error _ => rw [h1] at h; simp at h
    | ok r1 =>
      obtain ⟨n1, p1, t1⟩ := r1
      rw [h1] at h; simp only at h
      have hb1 := DnsRData.decodeName_bounds M tbl e s h12 hprior n1 p1 t1 h1
      cases h2 : Dns.decodeName M t1 e p1 with
      | error _ => rw [h2] at h; simp at h
      | ok r2 =>
        obtain ⟨n2, p2, t2⟩ := r2
        rw [h2] at h
        simp only [Dns.expectEnd, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
        by_cases hpe : p2 + 20 = e
        · rw [ite_eq_left hpe] at h; simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨-, rfl⟩ := h
          have hb2 := DnsRData.decodeName_bounds M t1 e p1 (by omega) hb1.2.2 n2 p2 t2 h2
          exact fun p hp => by have := hb2.2.2 p hp; omega
        · rw [ite_eq_right hpe] at h; cases h
  | _ => exact hext_prior opq h

/-- One record step from `Stage.Name`, `section ∈ {1, 2, 3}`, `have = 0`, `out = none`.
Connects `ReadMessage::run` directly to `Dns.decodeRecord` and `ReadMessage::opt_present`. -/
theorem record_step (msg : Slice U8) (m : RM) (tbl : Dns.Table)
    (hrep : DnsRData.TableRep m.lengths tbl) (hprior : DnsRData.Prior tbl m.offset.val)
    (h12 : 12 ≤ m.offset.val) (hle : m.offset.val ≤ msg.val.length)
    (hmax : msg.val.length + 65600 ≤ Usize.max)
    (hs : m.stage = .Name) (hs1 : 1 ≤ m.section.val) (hs3 : m.section.val ≤ 3)
    (hcnt : m.counts.val[m.section.val]! ≠ 0#u16)
    (hscan : m.scan = ⟨.Ok false, m.offset, 0#u8, 0#u8, none, 0#usize, .Allowed⟩)
    (hhv : m.have = 0#usize) (ho : m.out = none) :
    ∃ t m', dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run m (Slice.drop msg m.offset) =
        ok (t, m') ∧
      match Dns.decodeRecord wire(msg.val) true tbl m.offset.val with
      | .ok (.opt o, e, tbl') =>
        (m.section.val ≠ 3 →
          ∃ err, m'.out = some (.Err err) ∧ m'.stage = .Done ∧
            dns_message.ReadMessage.opt_present m' = ok true) ∧
        (m.section.val = 3 → m.opt_seen = true →
          ∃ err, m'.out = some (.Err err) ∧ m'.stage = .Done ∧
            dns_message.ReadMessage.opt_present m' = ok true) ∧
        (m.section.val = 3 → m.opt_seen = false →
          m.offset.val + t.val = e ∧ e ≤ msg.val.length ∧
          DnsRData.TableRep m'.lengths tbl' ∧ DnsRData.Prior tbl' e ∧
          m'.opt_seen = true ∧ m'.have = 0#usize ∧
          ∃ rec : dns_message.Record,
            rec.kind = 41#u16 ∧ rec.class.val = o.udpPayloadSize.val ∧
            rec.ttl.val / 2 ^ 24 % 256 = o.extendedRcode.val ∧
            rec.ttl.val / 2 ^ 16 % 256 = o.version.val ∧
            (rec.ttl.val / 2 ^ 15 % 2 == 1) = o.dnssecOk ∧
            rec.ttl.val % 2 ^ 15 = o.z.val ∧
            Dns.decodeOptions wire(msg.val) rec.data.end.val rec.data.start.val = .ok o.options ∧
            DnsRData.Completed { m with lengths := m'.lengths, offset := DnsRData.mkUsize e, opt_seen := true }
              m' (.Record .Additional rec))
      | .ok (.rr r, e, tbl') =>
        m.offset.val + t.val = e ∧ e ≤ msg.val.length ∧
        DnsRData.TableRep m'.lengths tbl' ∧ DnsRData.Prior tbl' e ∧
        m'.opt_seen = m.opt_seen ∧ m'.have = 0#usize ∧
        ∃ rec : dns_message.Record,
          rec.kind.val = r.type.val ∧ rec.class.val = r.rclass.val ∧
          rec.ttl.val = r.ttlRaw.val ∧ rec.kind ≠ 41#u16 ∧
          DnsRData.Completed { m with lengths := m'.lengths, offset := DnsRData.mkUsize e }
            m' (.Record (DnsRData.secOf m.section.val) rec)
      | .error err =>
        ((∃ err', m'.out = some (.Err err') ∧ m'.stage = .Done) ∨
         (m'.out = none ∧ (m'.stage = .Name ∨ m'.stage = .Record ∨ m'.stage = .Data) ∧
          m'.offset ≠ 0#usize ∧ m.offset.val + t.val = msg.val.length)) ∧
        dns_message.ReadMessage.opt_present m' = ok (
          m.opt_seen || err.isOptProblem ||
          match Dns.decodeName wire(msg.val) tbl msg.val.length m.offset.val with
          | .ok (_, e, _) => e + 2 ≤ msg.val.length && Dns.be16 wire(msg.val) e == 41
          | .error _ => false) := by
  let rest := Slice.drop msg m.offset
  have hrest_val : rest.val = (msg.val.drop m.offset.val).take (msg.val.length - m.offset.val) := by
    simp [rest, Slice.drop]
  have hfull : dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.full m = ok false := by
    simp [dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.full, hs, ho]
  have hget0 : core.slice.Slice.get (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
      rest { start := 0#usize } = ok (some rest) := by
    have := DnsData.get_from rest 0#usize (by simp)
    have hd : Slice.drop rest 0#usize = rest := by apply Slice.ext; simp [Slice.drop]
    rwa [hd] at this
  have hsec_ne0 : m.section ≠ 0#usize := fun h => by rw [h] at hs1; simp at hs1
  obtain ⟨st, hfold, hout⟩ := DnsName.name_field_gen msg.val m.offset msg.val.length .Allowed
    tbl m.lengths m.labels hrep hprior (le_refl _) (by omega)
  have hmax_rest : m.offset.val + rest.val.length ≤ Usize.max := by
    rw [hrest_val]; simp; omega
  obtain ⟨tn, hnr, hst_off, htn_le, hopen_all⟩ := DnsNameRun.run_fold _ rest m.offset
    m.lengths m.labels hmax_rest st (by rw [hrest_val]; exact hfold)
  have hnr' : dns_message.NameScan.run m.scan rest m.offset m.lengths m.labels =
      ok (tn, st.1, st.2.1, st.2.2.1) := by
    rw [hscan]; exact hnr
  have ho1_val : (core.num.Usize.saturating_add m.offset tn).val = m.offset.val + tn.val := by
    rw [core.num.Usize.saturating_add_val_eq, UScalar.max_USize_eq]
    have : rest.val.length = msg.val.length - m.offset.val := by rw [hrest_val]; simp
    exact Nat.min_eq_right (by omega)
  have hsat0_tn : core.num.Usize.saturating_add 0#usize tn = tn := by
    apply UScalar.eq_of_val_eq
    rw [core.num.Usize.saturating_add_val_eq, UScalar.max_USize_eq]; simp; scalar_tac
  simp only [DnsName.tblRead, DnsName.extra, List.append_nil] at hout
  unfold Dns.decodeRecord
  simp only [List.length_map]
  revert hout
  cases hdn : Dns.decodeName wire(msg.val) tbl msg.val.length m.offset.val with
  | error errN =>
    intro hne_ok
    have hnot_opt : errN.isOptProblem = false := by
      have hrl : ∀ n p' e', msg.val.length - p' = n → Dns.readLabels wire(msg.val) tbl msg.val.length p' = .error e' → e'.isOptProblem = false := by
        intro n; induction n using Nat.strong_induction_on with
        | _ n ih =>
        intro p' e' hn hr
        by_cases hlt : p' < msg.val.length
        · generalize hb : Dns.octet wire(msg.val) p' = b
          by_cases h0 : b = 0
          · rw [DnsName.rl_root wire(msg.val) tbl msg.val.length p' hlt (by rw [hb, h0])] at hr; cases hr
          · by_cases h64 : b < 64
            · rw [DnsName.rl_label wire(msg.val) tbl msg.val.length p' b hlt hb h0 h64] at hr
              by_cases hfit : p' + 1 + b ≤ msg.val.length
              · rw [ite_eq_left hfit] at hr
                cases hr2 : Dns.readLabels wire(msg.val) tbl msg.val.length (p' + 1 + b) with
                | ok _ => rw [hr2] at hr; simp [Bind.bind, Except.bind, pure, Except.pure] at hr
                | error e2 =>
                  rw [hr2] at hr; simp [Bind.bind, Except.bind] at hr; subst hr
                  exact ih (msg.val.length - (p' + 1 + b)) (by omega) (p' + 1 + b) e2 rfl hr2
              · rw [ite_eq_right hfit] at hr; cases hr; rfl
            · by_cases h192 : 192 ≤ b
              · rw [DnsName.rl_ptr wire(msg.val) tbl msg.val.length p' b hlt hb h192] at hr
                by_cases hfit : p' + 2 ≤ msg.val.length
                · rw [ite_eq_left hfit] at hr
                  cases hlu : List.lookup ((b - 192) * 256 + Dns.octet wire(msg.val) (p' + 1)) tbl with
                  | none => rw [hlu] at hr; cases hr; rfl
                  | some _ => rw [hlu] at hr; cases hr
                · rw [ite_eq_right hfit] at hr; cases hr; rfl
              · obtain ⟨e0, he0⟩ := DnsName.rl_ext wire(msg.val) tbl msg.val.length p' b hlt hb (by omega) (by omega)
                rw [he0] at hr; cases hr
                unfold Dns.readLabels at he0
                simp only [hlt, ↓reduceDIte, hb, h0, show ¬ b < 64 by omega, show ¬ 192 ≤ b by omega,
                  ↓reduceIte, throw, throwThe, MonadExceptOf.throw] at he0
                split_ifs at he0 <;> (cases he0; rfl)
        · rw [Dns.readLabels] at hr; simp [hlt, throw, throwThe, MonadExceptOf.throw] at hr; subst hr; rfl
      rw [DnsName.decodeName_eq] at hdn
      cases hr : Dns.readLabels wire(msg.val) tbl msg.val.length m.offset.val with
      | error e0 => rw [hr] at hdn; simp [Bind.bind, Except.bind] at hdn; subst hdn; exact hrl _ _ e0 rfl hr
      | ok r =>
        rw [hr] at hdn; simp [Bind.bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hdn
        split_ifs at hdn; cases hdn; rfl
    simp only [Bind.bind, Except.bind, hnot_opt, Bool.or_false]
    rcases hres : st.1.result with (_ | _) | e
    · have htn_all : tn.val = rest.val.length := hopen_all hres
      have hrest_len : rest.val.length = msg.val.length - m.offset.val := by rw [hrest_val]; simp
      let m1 : RM := { m with
        lengths := st.2.1,
        offset := core.num.Usize.saturating_add m.offset tn,
        scan := st.1,
        labels := st.2.2.1 }
      have hrn : dns_message.ReadMessage.run_name m rest = ok (tn, m1) := by
        unfold dns_message.ReadMessage.run_name dns_message.ReadMessage.name_step
        simp [hnr', lift, hres, Library.result_branch_ok, dns_message.ReadMessage.settle, m1]
      refine ⟨tn, m1, ?_, Or.inr ⟨ho, Or.inl hs,
        fun h => by have := congrArg UScalar.val h; simp [m1, ho1_val] at this; omega, by omega⟩, ?_⟩
      · change dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run m rest = ok (tn, m1)
        unfold dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run
        rw [dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run_loop]
        by_cases htn0 : tn = 0#usize
        · have hnil : rest.val = [] := by
            rw [← List.length_eq_zero_iff]; rw [htn0] at htn_all; simpa using htn_all.symm
          have hg0 : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice U8)
              rest 0#usize = ok none := by
            simp [core.slice.Slice.get, Slice.getElem?_Usize_eq, hnil]
          simp [hfull, hget0, dns_message.ReadMessage.run_stage, hs, hrn, htn0, hg0, lift]
          rw [htn0] at hsat0_tn; rw [hsat0_tn]
          rw [dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run_loop]; simp
        · have htn_val_nz : tn.val ≠ 0 := fun h => htn0 (UScalar.eq_of_val_eq h)
          have hget_end := DnsData.get_from rest tn htn_le
          have hdrop_nil : (Slice.drop rest tn).val = [] := by simp [Slice.drop, htn_all]
          have hg0 : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice U8)
              (Slice.drop rest tn) 0#usize = ok none := by
            simp [core.slice.Slice.get, Slice.getElem?_Usize_eq, hdrop_nil]
          have hnr0 : dns_message.NameScan.run m1.scan (Slice.drop rest tn) m1.offset m1.lengths m1.labels =
              ok (0#usize, m1.scan, m1.lengths, m1.labels) := by
            rw [dns_message.NameScan.run, dns_message.NameScan.run_loop]; simp [m1, hres, hg0]
            cases hst1 : st.1; rw [hst1] at hres; simp at hres; subst hres; rfl
          have hsat_o1 : core.num.Usize.saturating_add m1.offset 0#usize = m1.offset := by
            apply UScalar.eq_of_val_eq
            rw [core.num.Usize.saturating_add_val_eq, UScalar.max_USize_eq]; simp; scalar_tac
          have hrn0 : dns_message.ReadMessage.run_name m1 (Slice.drop rest tn) = ok (0#usize, m1) := by
            unfold dns_message.ReadMessage.run_name dns_message.ReadMessage.name_step
            simp [hnr0, lift, hsat_o1, m1, hres, Library.result_branch_ok, dns_message.ReadMessage.settle]
          have hfull1 : dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.full m1 = ok false := by
            simp [dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.full, m1, hs, ho]
          have hsat_tn0 : core.num.Usize.saturating_add tn 0#usize = tn := by
            apply UScalar.eq_of_val_eq
            rw [core.num.Usize.saturating_add_val_eq, UScalar.max_USize_eq]; simp; scalar_tac
          have htn_ne0 : (tn != 0#usize) = true := by simp [htn0]
          have hm1_st : m1.stage = .Name := hs
          simp [hfull, hget0, dns_message.ReadMessage.run_stage, hs, hrn, htn0, htn_val_nz, htn_ne0, lift, hsat0_tn]
          rw [dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run_loop]
          simp [hfull1, hget_end, dns_message.ReadMessage.run_stage, hm1_st, hrn0, hg0, lift, hsat_tn0]
          rw [dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run_loop]; simp
      · rw [opt_present_eq]; simp [m1, hhv]
    · exact absurd hres hne_ok
    · let m1 : RM := { m with
        lengths := st.2.1,
        offset := core.num.Usize.saturating_add m.offset tn,
        stage := .Done,
        scan := st.1,
        labels := st.2.2.1,
        out := some (.Err e) }
      have hrn : dns_message.ReadMessage.run_name m rest = ok (tn, m1) := by
        unfold dns_message.ReadMessage.run_name dns_message.ReadMessage.name_step
        simp [hnr', lift, hres, Library.result_branch_err,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          dns_message.ReadMessage.settle, m1]
      have htn_pos : 0 < tn.val := by
        have hlt_off := (DnsRData.nameScan_fold_props rest.val _ st hmax_rest (by rw [hrest_val]; exact hfold)).2.2 rfl
          (by intro hnil; rw [← hrest_val, hnil] at hfold; simp only [List.foldlM_nil, pure, ok.injEq] at hfold; rw [← hfold] at hres; simp at hres)
        simp only at hlt_off; omega
      have htn_val_nz : tn.val ≠ 0 := by omega
      have htn_ne0 : tn != 0#usize := by
        simp only [bne_iff_ne, ne_eq]; intro h; rw [h] at htn_pos; simp at htn_pos
      refine ⟨tn, m1, ?_, Or.inl ⟨e, rfl, rfl⟩, ?_⟩
      · change dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run m rest = ok (tn, m1)
        unfold dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run
        rw [dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run_loop]
        simp [hfull, hget0, dns_message.ReadMessage.run_stage, hs, hrn, htn_ne0, htn_val_nz, lift, hsat0_tn]
        exact DnsData.loop_out m1 rest tn (.Err e) rfl
      · rw [opt_present_eq]; simp [m1, hhv]
  | ok rdn =>
    obtain ⟨rname, eN, tbl'⟩ := rdn
    rintro ⟨hres, heN, hrep'⟩
    have hbounds := DnsRData.decodeName_bounds wire(msg.val) tbl msg.val.length m.offset.val h12 hprior rname eN tbl' hdn
    have htn_eq : m.offset.val + tn.val = eN := by omega
    have htn_pos : 0 < tn.val := by omega
    have htn_val_nz : tn.val ≠ 0 := by omega
    have htn_ne0 : tn != 0#usize := by
      simp only [bne_iff_ne, ne_eq]; intro h; rw [h] at htn_pos; simp at htn_pos
    let oN := core.num.Usize.saturating_add m.offset tn
    have hoN_val : oN.val = eN := by rw [ho1_val, htn_eq]
    have hscan_start : st.1.start = m.offset :=
      nameScan_fold_start _ _ st (by rw [← hrest_val]; exact hmax_rest) hfold
    let mR : RM := { m with
      lengths := st.2.1,
      offset := oN,
      stage := .Record,
      «name» := { wire := { start := st.1.start, «end» := oN } },
      scan := st.1,
      labels := st.2.2.1 }
    have hrn : dns_message.ReadMessage.run_name m rest = ok (tn, mR) := by
      unfold dns_message.ReadMessage.run_name dns_message.ReadMessage.name_step
      simp [hnr', lift, hres, Library.result_branch_ok, hsec_ne0,
        dns_message.ReadMessage.settle, mR, oN]
    have hstep1 : dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run m rest =
        DnsData.runLoop mR rest tn true := by
      unfold dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run
      rw [dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run_loop]
      simp [hfull, hget0, dns_message.ReadMessage.run_stage, hs, hrn, htn_ne0, htn_val_nz, lift,
        hsat0_tn, DnsData.runLoop]
    have hdropR : rest.val.drop tn.val = msg.val.drop eN := by
      simp [rest, Slice.drop, List.drop_drop, htn_eq]
    -- Check whether 10 fixed bytes remain after `eN`.
    by_cases h10 : eN + 10 > msg.val.length
    · simp only [Bind.bind, Except.bind, h10, ↓reduceIte, throw, throwThe, MonadExceptOf.throw,
        Dns.DecodeError.isOptProblem, Bool.or_false]
      obtain ⟨tf, of, hf, fxf, htfv, hofv, hhfv, -, hnew, hloopR⟩ :=
        fixed_short_loop rest 10 (msg.val.drop eN) mR tn (Or.inr (Or.inr ⟨rfl, rfl⟩)) ho
          (by simp [mR, hhv]; omega) (by simp [mR, hoN_val]; omega) hdropR htn_le
      refine ⟨tf, { mR with offset := of, fixed := fxf, «have» := hf },
        by rw [hstep1, hloopR],
        Or.inr ⟨ho, Or.inr (Or.inl rfl),
          fun h => by have := congrArg UScalar.val h; simp [mR, hoN_val] at hofv; simp at this; omega,
          by simp [htfv, htn_eq]; omega⟩, ?_⟩
      rw [opt_present_eq]
      have hsec_ne0b : (m.section != 0#usize) = true := by
        simp only [bne_iff_ne, ne_eq]; intro h; exact hsec_ne0 (by simp [h])
      simp only [mR, hsec_ne0b, Bool.true_and]
      have hhf_eq : hf.val = msg.val.length - eN := by simp [hhfv, mR, hhv, List.length_drop]
      by_cases h2 : eN + 2 ≤ msg.val.length
      · have hge2 : 2 ≤ hf.val := by omega
        have hlenf : fxf.val.length = 12 := by simp
        have hf0 : fxf.val[0]'(by omega) = msg.val[eN]! := by
          have := hnew 0 (by simp; omega)
          simpa [mR, hhv, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : 0 < fxf.val.length)] using this
        have hf1 : fxf.val[1]'(by omega) = msg.val[eN + 1]! := by
          have := hnew 1 (by simp; omega)
          simpa [mR, hhv, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : 1 < fxf.val.length)] using this
        have hbe := DnsFraming.be16_at msg.val eN h2
        have hiff : (fxf.val[0]'(by omega) = 0#u8 ∧ fxf.val[1]'(by omega) = 41#u8) ↔ Dns.be16 wire(msg.val) eN = 41 := by
          rw [hf0, hf1, hbe, be16_eq_41_iff]
        congr 1; simp only [hge2, h2, decide_true, Bool.true_and, Dns.RRType.opt,
          List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : 0 < fxf.val.length),
          List.getElem?_eq_getElem (by omega : 1 < fxf.val.length), Option.getD_some]
        by_cases h41 : Dns.be16 wire(msg.val) eN = 41
        · obtain ⟨ha, hb⟩ := hiff.mpr h41; simp [h41, ha, hb]
        · have hnot : ¬ (fxf.val[0]'(by omega) = 0#u8 ∧ fxf.val[1]'(by omega) = 41#u8) := fun h => h41 (hiff.mp h)
          by_cases ha : fxf.val[0]'(by omega) = 0#u8
          · have hb : fxf.val[1]'(by omega) ≠ 41#u8 := fun hb => hnot ⟨ha, hb⟩
            simp [h41, ha, hb]
          · simp [h41, ha]
      · have hlt2 : ¬ 2 ≤ hf.val := by omega
        simp [hlt2, h2]
    · simp only [Bind.bind, Except.bind, h10, ↓reduceIte]
      have h10le : eN + 10 ≤ msg.val.length := by omega
      have hfullR : dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.full mR = ok false := by
        simp [dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.full, mR, ho]
      have hget_remR := DnsData.get_from rest tn htn_le
      have hremR_val : (Slice.drop rest tn).val = msg.val.drop eN := by simpa [Slice.drop] using hdropR
      obtain ⟨fx10, hget_fx10, hfx10_val⟩ := DnsData.get_to (Slice.drop rest tn) 10#usize
        (by rw [hremR_val]; simp; omega)
      have hfx10_eq : fx10.val = (msg.val.drop eN).take 10 := by rw [hfx10_val, hremR_val]; rfl
      have hfx10_len : fx10.length = 10 := by simp [Slice.length, hfx10_eq]; omega
      have hlt0 : (0#usize).val < fx10.val.length := by rw [hfx10_eq]; simp; omega
      have hlt1 : (1#usize).val < fx10.val.length := by rw [hfx10_eq]; simp; omega
      have hfx10_0 : fx10.val[0]'hlt0 = msg.val[eN]! := by
        simp [hfx10_eq, List.getElem!_eq_getElem?_getD, show eN < msg.val.length by omega]
      have hfx10_1 : fx10.val[1]'hlt1 = msg.val[eN + 1]! := by
        simp [hfx10_eq, List.getElem!_eq_getElem?_getD, show eN + 1 < msg.val.length by omega]
      obtain ⟨a1, ha1, ha1v⟩ := Library.ok_of_spec (Array.update_spec mR.fixed 0#usize (fx10.val[0]'hlt0) (by simp))
      obtain ⟨a2, ha2, ha2v⟩ := Library.ok_of_spec (Array.update_spec a1 1#usize (fx10.val[1]'hlt1) (by simp))
      have ha2_0 : a2.val[0]! = msg.val[eN]! := by
        have hlen12 : mR.fixed.val.length = 12 := by simp
        simp [ha2v, ha1v, List.getElem!_eq_getElem?_getD, hlen12, hfx10_0]
      have ha2_1 : a2.val[1]! = msg.val[eN + 1]! := by
        have hlen12 : a1.val.length = 12 := by simp
        simp [ha2v, List.getElem!_eq_getElem?_getD, hlen12, hfx10_1]
      let oS := core.num.Usize.saturating_add oN 10#usize
      have hoS_val : oS.val = eN + 10 := by
        rw [core.num.Usize.saturating_add_val_eq, UScalar.max_USize_eq, hoN_val]; simp; omega
      let b0 := msg.val[eN]!
      let b1 := msg.val[eN + 1]!
      let b2 := msg.val[eN + 2]!
      let b3 := msg.val[eN + 3]!
      let b4 := msg.val[eN + 4]!
      let b5 := msg.val[eN + 5]!
      let b6 := msg.val[eN + 6]!
      let b7 := msg.val[eN + 7]!
      let b8 := msg.val[eN + 8]!
      let b9 := msg.val[eN + 9]!
      let kind := core.num.U16.from_be_bytes (Array.make 2#usize [b0, b1])
      let cls := core.num.U16.from_be_bytes (Array.make 2#usize [b2, b3])
      let ttl := core.num.U32.from_be_bytes (Array.make 4#usize [b4, b5, b6, b7])
      let rdlen := core.num.U16.from_be_bytes (Array.make 2#usize [b8, b9])
      have hkind_v : kind.val = Dns.be16 wire(msg.val) eN := by
        rw [Pz.be16_val, DnsFraming.be16_at msg.val eN (by omega)]
      have hcls_v : cls.val = Dns.be16 wire(msg.val) (eN + 2) := by
        rw [Pz.be16_val, DnsFraming.be16_at msg.val (eN + 2) (by omega)]
      have httl_v : ttl.val = Dns.be32 wire(msg.val) (eN + 4) := by
        rw [Pz.be32_val, be32_at msg.val (eN + 4) (by omega)]
      have hrdlen_v : rdlen.val = Dns.be16 wire(msg.val) (eN + 8) := by
        rw [Pz.be16_val, DnsFraming.be16_at msg.val (eN + 8) (by omega)]
      have hsplit10 : ∃ (arr10 : Std.Array U8 10#usize) (rest10 : Slice U8),
          fictionet_pz.split 10#usize fx10 = ok (some (arr10, rest10)) ∧
          arr10.val = [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9] := by
        rw [Pz.split_eq, dite_eq_right (by simp [hfx10_len])]
        refine ⟨_, _, rfl, ?_⟩
        rw [Pz.headOf_val, hfx10_eq, List.take_take, show (10#usize : Usize).val = 10 by rfl, Nat.min_self]
        have hlt : ∀ j < 10, eN + j < msg.val.length := fun j hj => by omega
        have hb_eq : ∀ j (hj : j < 10), msg.val[eN + j]'(hlt j hj) = msg.val[eN + j]! := fun j hj => by
          simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (hlt j hj)]
        apply List.ext_getElem (by
          rw [List.length_take, List.length_drop]
          change min 10 (msg.val.length - eN) = 10; omega)
        intro j hj1 hj2
        simp only [List.getElem_take, List.getElem_drop]
        simp only [List.length_cons, List.length_nil] at hj2
        have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hb_eq 0 (by decide)
        · exact hb_eq 1 (by decide)
        · exact hb_eq 2 (by decide)
        · exact hb_eq 3 (by decide)
        · exact hb_eq 4 (by decide)
        · exact hb_eq 5 (by decide)
        · exact hb_eq 6 (by decide)
        · exact hb_eq 7 (by decide)
        · exact hb_eq 8 (by decide)
        · exact hb_eq 9 (by decide)
      obtain ⟨arr10, rest10, hsp10, harr10⟩ := hsplit10
      have hidx : ∀ (i : Usize) (v : U8), arr10.val[i.val]? = some v →
          Array.index_usize arr10 i = ok v := by
        intro i v hi
        have hlt : i.val < arr10.val.length := by
          cases h : arr10.val[i.val]? <;> simp [h] at hi
          exact (List.getElem?_eq_some_iff.mp h).1
        obtain ⟨x, hx, hxv⟩ := Library.ok_of_spec (Array.index_usize_spec arr10 i (by simpa using hlt))
        rw [hx]; congr 1
        have := List.getElem?_eq_getElem hlt
        rw [hi] at this; simp at this; rw [hxv, this]
      have hi0 : Array.index_usize arr10 0#usize = ok b0 := hidx 0#usize b0 (by rw [harr10]; rfl)
      have hi1 : Array.index_usize arr10 1#usize = ok b1 := hidx 1#usize b1 (by rw [harr10]; rfl)
      have hi2 : Array.index_usize arr10 2#usize = ok b2 := hidx 2#usize b2 (by rw [harr10]; rfl)
      have hi3 : Array.index_usize arr10 3#usize = ok b3 := hidx 3#usize b3 (by rw [harr10]; rfl)
      have hi4 : Array.index_usize arr10 4#usize = ok b4 := hidx 4#usize b4 (by rw [harr10]; rfl)
      have hi5 : Array.index_usize arr10 5#usize = ok b5 := hidx 5#usize b5 (by rw [harr10]; rfl)
      have hi6 : Array.index_usize arr10 6#usize = ok b6 := hidx 6#usize b6 (by rw [harr10]; rfl)
      have hi7 : Array.index_usize arr10 7#usize = ok b7 := hidx 7#usize b7 (by rw [harr10]; rfl)
      have hi8 : Array.index_usize arr10 8#usize = ok b8 := hidx 8#usize b8 (by rw [harr10]; rfl)
      have hi9 : Array.index_usize arr10 9#usize = ok b9 := hidx 9#usize b9 (by rw [harr10]; rfl)
      have hrd_u16 : rdlen.val < 2 ^ 16 := by scalar_tac
      have hrd_us : (core.convert.num.FromUsizeU16.from rdlen).val = rdlen.val :=
        core.convert.num.FromUsizeU16.from_val_eq rdlen
      have hrend_max : eN + 10 + rdlen.val + 32 ≤ Usize.max := by omega
      obtain ⟨oE, hoE, hoEv⟩ : ∃ oE : Usize,
          Usize.checked_add oS (core.convert.num.FromUsizeU16.from rdlen) = some oE ∧
          oE.val = eN + 10 + rdlen.val := by
        have hsp := Usize.checked_add_bv_spec oS (core.convert.num.FromUsizeU16.from rdlen)
        cases hca : Usize.checked_add oS (core.convert.num.FromUsizeU16.from rdlen) with
        | none => rw [hca] at hsp; simp only at hsp; omega
        | some v => rw [hca] at hsp; exact ⟨v, rfl, by omega⟩
      let rec0 : dns_message.Record :=
        { «name» := mR.name, kind := kind, «class» := cls, ttl := ttl,
          data := { start := oS, «end» := oE } }
      let mBase : RM := { mR with offset := oS, fixed := a2, «have» := 10#usize, record := rec0 }
      let tk10 := core.num.Usize.saturating_add tn 10#usize
      have htk10_val : tk10.val = tn.val + 10 := by
        rw [core.num.Usize.saturating_add_val_eq, UScalar.max_USize_eq]; simp; omega
      have htk10_le : tk10.val ≤ rest.val.length := by
        rw [hrest_val]; simp; omega
      have hdrop10 : rest.val.drop tk10.val = msg.val.drop (eN + 10) := by
        rw [hrest_val, List.take_of_length_le (by simp), List.drop_drop, htk10_val]
        congr 1; omega
      have hkind_41_iff : (a2.val[0]! = 0#u8 ∧ a2.val[1]! = 41#u8) ↔ kind = 41#u16 := by
        rw [ha2_0, ha2_1, ← be16_eq_41_iff, ← DnsFraming.be16_at msg.val eN (by omega), ← hkind_v]
        constructor
        · intro h; exact UScalar.eq_of_val_eq (by simpa using h)
        · intro h; rw [h]; rfl
      -- Common helper for `run_fixed` on `mR` up to `fixed_done`.
      have hrf_to_done : ∀ (rF : core.result.Result Unit dns_message.Error) (mD : RM),
          dns_message.ReadMessage.fixed_done { mR with offset := oS, fixed := a2, «have» := 10#usize } fx10 =
            ok (rF, mD) →
          ∃ mS, dns_message.ReadMessage.settle mD rF = ok mS ∧
            dns_message.ReadMessage.run_fixed mR (Slice.drop rest tn) = ok (10#usize, mS) := by
        intro rF mD hfd
        have hset : ∃ mS, dns_message.ReadMessage.settle mD rF = ok mS := by
          cases rF with
          | Ok _ => exact ⟨mD, by simp [dns_message.ReadMessage.settle]⟩
          | Err err => exact ⟨{ mD with stage := .Done, out := some (.Err err) },
              by simp [dns_message.ReadMessage.settle]⟩
        obtain ⟨mS, hms⟩ := hset
        refine ⟨mS, hms, ?_⟩
        unfold dns_message.ReadMessage.run_fixed
        simp only [dns_message.ReadMessage.fixed_size, mR, hhv, bne_self_eq_false,
          Bool.false_eq_true, ↓reduceIte, hget_fx10, bind_ok]
        have ha1' : Array.update m.fixed 0#usize (fx10.val[0]'hlt0) = ok a1 := ha1
        simp only [core.slice.Slice.get, Slice.getElem?_Usize_eq, List.getElem?_eq_getElem hlt0,
          List.getElem?_eq_getElem hlt1, lift, bind_ok]
        simp only [show (0#usize : Usize).val = 0 by rfl, show (1#usize : Usize).val = 1 by rfl,
          ha1', ha2, bind_ok]
        change (do
          let (result, self1) ← dns_message.ReadMessage.fixed_done
            { mR with offset := oS, fixed := a2, «have» := 10#usize } fx10
          let self2 ← dns_message.ReadMessage.settle self1 result
          ok (10#usize, self2)) = ok (10#usize, mS)
        simp [hfd, hms]
      -- Common helper for the prefix of `fixed_done` (unpacking the 10 bytes + `oE`).
      have hfd_prefix : ∀ (rhs : Result ((core.result.Result Unit dns_message.Error) × RM)),
          (if kind = 41#u16 then
            if mR.section != 3#usize then
              ok (core.result.Result.Err (dns_message.Error.Opt .OutsideAdditional), mBase)
            else do
              let i2 ← fictionet_codec.parse.Span.len mR.name.wire
              if i2 != 1#usize then
                ok (core.result.Result.Err (dns_message.Error.Opt .NameNotRoot), mBase)
              else if mR.opt_seen then
                ok (core.result.Result.Err (dns_message.Error.Opt .Multiple), mBase)
              else do
                let i3 ← lift (core.convert.num.FromUsizeU16.from rdlen)
                let r1 ← dns_message.DataRule.new kind cls i3 oS
                let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
                match cf1 with
                | .Continue val1 =>
                  if rdlen = 0#u16 then do
                    let (r2, self1) ← dns_message.ReadMessage.record_done
                      { mBase with stage := .Data, data := val1, opt_seen := true }
                    let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
                    match cf2 with
                    | .Continue _ => ok (core.result.Result.Ok (), self1)
                    | .Break residual => do
                      let r3 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                        Unit (core.convert.FromSame dns_message.Error) residual
                      ok (r3, self1)
                  else ok (core.result.Result.Ok (), { mBase with stage := .Data, data := val1, opt_seen := true })
                | .Break residual => do
                  let r2 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                    Unit (core.convert.FromSame dns_message.Error) residual
                  ok (r2, { mBase with opt_seen := true })
          else do
            let i2 ← lift (core.convert.num.FromUsizeU16.from rdlen)
            let r1 ← dns_message.DataRule.new kind cls i2 oS
            let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
            match cf1 with
            | .Continue val1 =>
              if rdlen = 0#u16 then do
                let (r2, self1) ← dns_message.ReadMessage.record_done
                  { mBase with stage := .Data, data := val1 }
                let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
                match cf2 with
                | .Continue _ => ok (core.result.Result.Ok (), self1)
                | .Break residual => do
                  let r3 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                    Unit (core.convert.FromSame dns_message.Error) residual
                  ok (r3, self1)
              else ok (core.result.Result.Ok (), { mBase with stage := .Data, data := val1 })
            | .Break residual => do
              let r2 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                Unit (core.convert.FromSame dns_message.Error) residual
              ok (r2, mBase)) = rhs →
          dns_message.ReadMessage.fixed_done { mR with offset := oS, fixed := a2, «have» := 10#usize } fx10 = rhs := by
        intro rhs hrhs
        have hfd_gen : ∀ (self : RM),
            self.stage = .Record → self.offset = oS →
            dns_message.ReadMessage.fixed_done self fx10 =
              (let rec1 : dns_message.Record :=
                { «name» := self.name, kind := kind, «class» := cls, ttl := ttl,
                  data := { start := oS, «end» := oE } }
               let mB : RM := { self with stage := .Record, record := rec1 }
               if kind = 41#u16 then
                 if self.section != 3#usize then
                   ok (core.result.Result.Err (dns_message.Error.Opt .OutsideAdditional), mB)
                 else do
                   let i2 ← fictionet_codec.parse.Span.len self.name.wire
                   if i2 != 1#usize then
                     ok (core.result.Result.Err (dns_message.Error.Opt .NameNotRoot), mB)
                   else if self.opt_seen then
                     ok (core.result.Result.Err (dns_message.Error.Opt .Multiple), mB)
                   else do
                     let i3 ← lift (core.convert.num.FromUsizeU16.from rdlen)
                     let r1 ← dns_message.DataRule.new kind cls i3 oS
                     let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
                     match cf1 with
                     | .Continue val1 =>
                       if rdlen = 0#u16 then do
                         let (r2, self1) ← dns_message.ReadMessage.record_done
                           { mB with stage := .Data, data := val1, opt_seen := true }
                         let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
                         match cf2 with
                         | .Continue _ => ok (core.result.Result.Ok (), self1)
                         | .Break residual => do
                           let r3 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                             Unit (core.convert.FromSame dns_message.Error) residual
                           ok (r3, self1)
                       else ok (core.result.Result.Ok (), { mB with stage := .Data, data := val1, opt_seen := true })
                     | .Break residual => do
                       let r2 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                         Unit (core.convert.FromSame dns_message.Error) residual
                       ok (r2, { mB with opt_seen := true })
               else do
                 let i2 ← lift (core.convert.num.FromUsizeU16.from rdlen)
                 let r1 ← dns_message.DataRule.new kind cls i2 oS
                 let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
                 match cf1 with
                 | .Continue val1 =>
                   if rdlen = 0#u16 then do
                     let (r2, self1) ← dns_message.ReadMessage.record_done
                       { mB with stage := .Data, data := val1 }
                     let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
                     match cf2 with
                     | .Continue _ => ok (core.result.Result.Ok (), self1)
                     | .Break residual => do
                       let r3 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                         Unit (core.convert.FromSame dns_message.Error) residual
                       ok (r3, self1)
                   else ok (core.result.Result.Ok (), { mB with stage := .Data, data := val1 })
                 | .Break residual => do
                   let r2 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                     Unit (core.convert.FromSame dns_message.Error) residual
                   ok (r2, mB)) := by
          intro self hst_s hoff_s
          cases self; simp only at hst_s hoff_s; subst hst_s hoff_s
          have hoE' : Usize.checked_add oS
              (core.convert.num.FromUsizeU16.from
                (core.num.U16.from_be_bytes (Array.make 2#usize [b8, b9]))) = some oE := hoE
          unfold dns_message.ReadMessage.fixed_done
          simp [hsp10, hi0, hi1, hi2, hi3, hi4, hi5, hi6, hi7, hi8, hi9, lift, hoE',
            core.option.Option.ok_or, Library.result_branch_ok, kind, cls, ttl, rdlen]
          rfl
        exact (hfd_gen { mR with offset := oS, fixed := a2, «have» := 10#usize } rfl rfl).trans hrhs
      -- Common helper for one step of `runLoop mR rest tn true` after `run_fixed`.
      have hrun10_err : ∀ (err : dns_message.Error) (mD : RM),
          dns_message.ReadMessage.fixed_done { mR with offset := oS, fixed := a2, «have» := 10#usize } fx10 =
            ok (.Err err, mD) →
          DnsData.runLoop mR rest tn true =
            ok (tk10, { mD with stage := .Done, out := some (.Err err) }) := by
        intro err mD hfd
        obtain ⟨mS, hms, hrf⟩ := hrf_to_done (.Err err) mD hfd
        simp only [dns_message.ReadMessage.settle, ok.injEq] at hms; subst hms
        rw [DnsData.runLoop, dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run_loop]
        simp [hfullR, hget_remR, dns_message.ReadMessage.run_stage, mR, hrf, lift, tk10,
          show (10#usize != 0#usize) = true by decide]
        exact DnsData.loop_out _ rest tk10 (.Err err) rfl
      have hrun10_next : ∀ (mD : RM),
          dns_message.ReadMessage.fixed_done { mR with offset := oS, fixed := a2, «have» := 10#usize } fx10 =
            ok (.Ok (), mD) →
          DnsData.runLoop mR rest tn true = DnsData.runLoop mD rest tk10 true := by
        intro mD hfd
        obtain ⟨mS, hms, hrf⟩ := hrf_to_done (.Ok ()) mD hfd
        simp only [dns_message.ReadMessage.settle, ok.injEq] at hms; subst hms
        rw [DnsData.runLoop, dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run_loop]
        simp [hfullR, hget_remR, dns_message.ReadMessage.run_stage, mR, hrf, lift, tk10,
          show (10#usize != 0#usize) = true by decide, DnsData.runLoop]
      -- Now dispatch on `kind = 41#u16` vs `kind ≠ 41#u16`!
      by_cases hk41 : kind = 41#u16
      · have hbe41 : Dns.be16 wire(msg.val) eN = Dns.RRType.opt := by
          rw [← hkind_v, hk41]; rfl
        have ha2_opt : a2.val[0]! = 0#u8 ∧ a2.val[1]! = 41#u8 := hkind_41_iff.mpr hk41
        -- Case 1a: `section ≠ 3` → `Err (.Opt .OutsideAdditional)`, `opt_present = ok true`.
        by_cases hsec3 : m.section.val = 3
        · -- `section = 3`: check root name (`Span.len mR.name.wire = 1 ↔ octet pos = 0`).
          have hsec3u : m.section = 3#usize := UScalar.eq_of_val_eq (by simpa using hsec3)
          have hspan_len : fictionet_codec.parse.Span.len mR.name.wire =
              ok (core.num.Usize.saturating_sub oN m.offset) := by
            simp [fictionet_codec.parse.Span.len, mR, hscan_start]
          have hspan_val : (core.num.Usize.saturating_sub oN m.offset).val = eN - m.offset.val := by
            rw [DnsRData.usize_sat_sub_val, hoN_val]
          have hroot_iff : core.num.Usize.saturating_sub oN m.offset = 1#usize ↔
              Dns.octet wire(msg.val) m.offset.val = 0 := by
            rw [← decodeName_len1_iff wire(msg.val) tbl msg.val.length m.offset.val rname eN tbl' hdn]
            constructor
            · intro h; rw [← hspan_val, h]; rfl
            · intro h; exact UScalar.eq_of_val_eq (by rw [hspan_val, h]; rfl)
          -- Check if `eN + 10 + rdlen > msg.length` FIRST vs root name!
          -- Wait: in `Dns.decodeRecord`, `rend > msg.length` is checked BEFORE `type == 41`!
          -- In `fixed_done`, `section`, `Span.len`, `opt_seen` are checked BEFORE `rend > msg.length`!
          -- In ALL error cases of `kind = 41`, BOTH sides have `opt_present = ok true`!
          by_cases hroot : Dns.octet wire(msg.val) m.offset.val = 0
          · have hlen1 : core.num.Usize.saturating_sub oN m.offset = 1#usize := hroot_iff.mpr hroot
            by_cases hseen : m.opt_seen = true
            · -- Multiple OPT: `fixed_done` fails with `Err (.Opt .Multiple)`, `opt_present = ok true`.
              have hfd : dns_message.ReadMessage.fixed_done { mR with offset := oS, fixed := a2, «have» := 10#usize } fx10 =
                  ok (.Err (.Opt .Multiple), mBase) :=
                hfd_prefix _ (by simp [hk41, mR, hsec3u, hspan_len, hlen1, hseen])
              have hrunE := hrun10_err (.Opt .Multiple) mBase hfd
              have hoptT : dns_message.ReadMessage.opt_present { mBase with stage := .Done, out := some (.Err (.Opt .Multiple)) } = ok true := by
                rw [opt_present_eq]; simp [mBase, mR, hseen]
              by_cases hcut : eN + 10 + Dns.be16 wire(msg.val) (eN + 8) > msg.val.length
              · simp only [hcut, ↓reduceIte, throw, throwThe, MonadExceptOf.throw]
                exact ⟨tk10, _, by rw [hstep1, hrunE], Or.inl ⟨_, rfl, rfl⟩, by rw [hoptT]; simp [hseen]⟩
              · simp only [hcut, ↓reduceIte, hbe41, beq_self_eq_true, hroot, bne_self_eq_false, Bool.false_eq_true]
                cases hdo : Dns.decodeOptions wire(msg.val) (eN + 10 + Dns.be16 wire(msg.val) (eN + 8)) (eN + 10) with
                | error _ =>
                  simp only [Bind.bind, Except.bind]
                  exact ⟨tk10, _, by rw [hstep1, hrunE], Or.inl ⟨_, rfl, rfl⟩, by rw [hoptT]; simp [hseen]⟩
                | ok opts =>
                  simp only [Bind.bind, Except.bind, pure, Except.pure]
                  exact ⟨tk10, _, by rw [hstep1, hrunE],
                    fun hne => absurd hsec3 hne,
                    fun _ _ => ⟨_, rfl, rfl, hoptT⟩,
                    fun _ hf => absurd hseen (by simp [hf])⟩
            · -- `section = 3`, root name, `opt_seen = false`!
              have hseenF : m.opt_seen = false := by
                cases hm : m.opt_seen with
                | false => rfl
                | true => exact absurd hm hseen
              have hnew41 : dns_message.DataRule.new 41#u16 cls (core.convert.num.FromUsizeU16.from rdlen) oS =
                  ok (.Ok (.Options 0#u8 0#u16 0#u16)) := by
                unfold dns_message.DataRule.new; simp only [↓reduceIte]
              by_cases hcut : eN + 10 + Dns.be16 wire(msg.val) (eN + 8) > msg.val.length
              · -- Truncated OPT RDATA!
                simp only [hcut, ↓reduceIte, throw, throwThe, MonadExceptOf.throw]
                have hrd_nz : rdlen ≠ 0#u16 := fun h => by rw [← hrdlen_v, h] at hcut; simp at hcut; omega
                let mData : RM := { mBase with stage := .Data, data := .Options 0#u8 0#u16 0#u16, opt_seen := true }
                have hfd : dns_message.ReadMessage.fixed_done { mR with offset := oS, fixed := a2, «have» := 10#usize } fx10 =
                    ok (.Ok (), mData) :=
                  hfd_prefix _ (by simp [hk41, mR, hsec3u, show (3#usize != 3#usize) = false by decide,
                    hspan_len, hlen1, hseenF, lift, hnew41, Library.result_branch_ok, hrd_nz, mData])
                have hstep2 := hrun10_next mData hfd
                obtain ⟨tf, mf, hloop, hoptF, -, -, -, hoffF, houtF⟩ :=
                  DnsRData.data_stage_truncated msg.val rest mData tk10 tbl'
                    hrep' (fun p hp => by have := hbounds.2.2 p hp; simp [mData, mBase, hoS_val]; omega)
                    (by simp [mData, mBase, hoS_val]; omega) rfl ho
                    (by simp [mData, DnsRData.ValidRule]) (by simp [mData, mBase, hoS_val]; omega)
                    (by simp [mData, mBase, rec0, hoEv]; omega) (by simp [mData, mBase, rec0, hoEv]; omega)
                    (by simpa [mData, mBase, hoS_val] using hdrop10) htk10_le
                have hoptT : dns_message.ReadMessage.opt_present mf = ok true := by
                  rw [opt_present_eq]; simp [hoptF, mData]
                refine ⟨tf, mf, by rw [hstep1, hstep2, hloop], ?_, ?_⟩
                · rcases houtF with ⟨err', hout', hst'⟩ | ⟨hout', hst', htf'⟩
                  · exact Or.inl ⟨err', hout', hst'⟩
                  · exact Or.inr ⟨hout', Or.inr (Or.inr hst'),
                      fun h => by rw [h] at hoffF; simp at hoffF,
                      by rw [htf', hrest_val]; simp; omega⟩
                · rw [hoptT]; simp [show eN + 2 ≤ msg.val.length by omega, hbe41, Dns.RRType.opt]
              · -- Full OPT RDATA (`eN + 10 + rdlen ≤ msg.length`)!
                have hle_rend : eN + 10 + rdlen.val ≤ msg.val.length := by rw [hrdlen_v]; omega
                simp only [hcut, ↓reduceIte, hbe41, beq_self_eq_true, hroot, ne_eq, not_true_eq_false,
                  bne_self_eq_false, Bool.false_eq_true]
                have hdrop_split : rest.val.drop tk10.val =
                    (msg.val.drop (eN + 10)).take rdlen.val ++ msg.val.drop (eN + 10 + rdlen.val) := by
                  rw [hdrop10]; exact (List.take_append_drop rdlen.val (msg.val.drop (eN + 10))).symm.trans
                    (by simp [List.drop_drop])
                obtain ⟨rNew, hrNew, hbody⟩ :=
                  DnsRData.data_stage_rfc msg.val rest (msg.val.drop (eN + 10 + rdlen.val))
                    41#u16 cls rdlen { mBase with opt_seen := true } tk10 tbl' (eN + 10 + rdlen.val)
                    (by simp [mBase, hoS_val]) hrep'
                    (fun p hp => by have := hbounds.2.2 p hp; simp [mBase, hoS_val]; omega)
                    (by simp [mBase, hoS_val]; omega) (by simp [mBase, rec0, hoEv]) hle_rend hrend_max
                    (by simpa [mBase, hoS_val] using hdrop_split) hs1 hs3 hcnt ho
                simp only [mBase] at hrNew
                rw [hnew41, ok.injEq] at hrNew; subst hrNew
                obtain ⟨h0_opt, hpos_opt⟩ := hbody
                have hrec_fields :
                    rec0.kind = 41#u16 ∧ rec0.class.val = (Dns.bits 16 (Dns.be16 wire(msg.val) (eN + 2))).val ∧
                    rec0.ttl.val / 2 ^ 24 % 256 = (Dns.bits 8 (Dns.be32 wire(msg.val) (eN + 4) / 2 ^ 24)).val ∧
                    rec0.ttl.val / 2 ^ 16 % 256 = (Dns.bits 8 (Dns.be32 wire(msg.val) (eN + 4) / 2 ^ 16)).val ∧
                    (rec0.ttl.val / 2 ^ 15 % 2 == 1) = (Dns.be32 wire(msg.val) (eN + 4) / 2 ^ 15 % 2 == 1) ∧
                    rec0.ttl.val % 2 ^ 15 = (Dns.bits 15 (Dns.be32 wire(msg.val) (eN + 4))).val := by
                  have hcls_lt : cls.val < 2 ^ 16 := by simpa using cls.hBounds
                  refine ⟨hk41, ?_, ?_, ?_, ?_, ?_⟩
                  · simp [rec0, Dns.bits, ← hcls_v, Nat.mod_eq_of_lt hcls_lt]
                  · simp [rec0, Dns.bits, ← httl_v]
                  · simp [rec0, Dns.bits, ← httl_v]
                  · simp [rec0, ← httl_v]
                  · simp [rec0, Dns.bits, ← httl_v]
                by_cases hrd0 : rdlen = 0#u16
                · obtain ⟨res0, mFin, hrd_call, hres_ok, ⟨opts, hdo⟩, hcomp⟩ := h0_opt hrd0
                  simp only [↓reduceIte, mBase, hoS_val] at hres_ok hdo hcomp
                  subst hres_ok
                  have hfd : dns_message.ReadMessage.fixed_done { mR with offset := oS, fixed := a2, «have» := 10#usize } fx10 =
                      ok (.Ok (), mFin) :=
                    hfd_prefix _ (by
                      simp only [hk41, ↓reduceIte, mR, hsec3u, show (3#usize != 3#usize) = false by decide,
                        Bool.false_eq_true, hspan_len, bind_ok, hlen1, bne_self_eq_false, hseenF, lift, hnew41,
                        Library.result_branch_ok]
                      rw [ite_eq_left hrd0, show ({ mBase with stage := .Data, data := .Options 0#u8 0#u16 0#u16, opt_seen := true } : RM) =
                        { { mBase with opt_seen := true } with stage := .Data, data := .Options 0#u8 0#u16 0#u16 } from rfl,
                        hrd_call]
                      simp [Library.result_branch_ok])
                  have hstep2 := hrun10_next mFin hfd
                  obtain ⟨z, s', hz, hc', hs', hsec', hst', hl', ho', hsc', hhv', hopt', hout'⟩ := hcomp
                  have hrunF : DnsData.runLoop mFin rest tk10 true = ok (tk10, mFin) :=
                    DnsData.loop_out mFin rest tk10 _ hout'
                  rw [← hrdlen_v, hdo]; simp only [Bind.bind, Except.bind, pure, Except.pure]
                  refine ⟨tk10, mFin, by rw [hstep1, hstep2, hrunF],
                    fun hne => absurd hsec3 hne, fun _ ht => by simp [hseenF] at ht, fun _ _ => ?_⟩
                  have hmkE : oE = DnsRData.mkUsize (eN + 10 + rdlen.val) :=
                    UScalar.eq_of_val_eq (by rw [hoEv, DnsRData.mkUsize_val _ (by omega)])
                  have hcomp' : DnsRData.Completed
                      { m with lengths := mFin.lengths, offset := DnsRData.mkUsize (eN + 10 + rdlen.val), opt_seen := true }
                      mFin (.Record .Additional rec0) := by
                    have hsec_eq : DnsRData.secOf m.section.val = .Additional := by simp [DnsRData.secOf, hsec3]
                    rw [hsec_eq] at hout'
                    exact ⟨z, s', hz, hc', hs', hsec', hst', rfl, by simp [ho', mBase, rec0, hmkE],
                      by simp [hsc', mBase, rec0, hmkE], hhv', hopt', hout'⟩
                  exact ⟨by rw [htk10_val, hrd0]; simp; omega, hle_rend,
                    by rw [hl']; exact hrep',
                    fun p hp => by have := hbounds.2.2 p hp; omega,
                    hopt', hhv',
                    rec0, hrec_fields.1, hrec_fields.2.1, hrec_fields.2.2.1, hrec_fields.2.2.2.1,
                    hrec_fields.2.2.2.2.1, hrec_fields.2.2.2.2.2,
                    by simpa [rec0, hoS_val, hoEv] using hdo, hcomp'⟩
                · obtain ⟨tf, mf, hloop, hres_pos⟩ := hpos_opt hrd0
                  simp only [↓reduceIte, mBase, hoS_val] at hres_pos
                  let mData : RM := { mBase with stage := .Data, data := .Options 0#u8 0#u16 0#u16, opt_seen := true }
                  have hfd : dns_message.ReadMessage.fixed_done { mR with offset := oS, fixed := a2, «have» := 10#usize } fx10 =
                      ok (.Ok (), mData) :=
                    hfd_prefix _ (by simp [hk41, mR, hsec3u, show (3#usize != 3#usize) = false by decide,
                      hspan_len, hlen1, hseenF, lift, hnew41, Library.result_branch_ok, hrd0, mData])
                  have hstep2 := hrun10_next mData hfd
                  rw [← hrdlen_v]
                  revert hres_pos
                  cases hdo : Dns.decodeOptions wire(msg.val) (eN + 10 + rdlen.val) (eN + 10) with
                  | error errO =>
                    rintro ⟨err', hout', hst', hopt', -, -, -⟩
                    simp only [Bind.bind, Except.bind]
                    have hoptT : dns_message.ReadMessage.opt_present mf = ok true := by
                      rw [opt_present_eq]; simp [hopt']
                    exact ⟨tf, mf, by rw [hstep1, hstep2, hloop], Or.inl ⟨err', hout', hst'⟩,
                      by rw [hoptT]; simp [show eN + 2 ≤ msg.val.length by omega, hbe41, Dns.RRType.opt]⟩
                  | ok opts =>
                    rintro ⟨htf, hcomp⟩
                    simp only [Bind.bind, Except.bind, pure, Except.pure]
                    refine ⟨tf, mf, by rw [hstep1, hstep2, hloop],
                      fun hne => absurd hsec3 hne, fun _ ht => by simp [hseenF] at ht, fun _ _ => ?_⟩
                    have hmkE : oE = DnsRData.mkUsize (eN + 10 + rdlen.val) :=
                      UScalar.eq_of_val_eq (by rw [hoEv, DnsRData.mkUsize_val _ (by omega)])
                    obtain ⟨z, s', hz, hc', hs', hsec', hst', hl', ho', hsc', hhv', hopt', hout'⟩ := hcomp
                    have hcomp' : DnsRData.Completed
                        { m with lengths := mf.lengths, offset := DnsRData.mkUsize (eN + 10 + rdlen.val), opt_seen := true }
                        mf (.Record .Additional rec0) := by
                      have hsec_eq : DnsRData.secOf m.section.val = .Additional := by simp [DnsRData.secOf, hsec3]
                      rw [hsec_eq] at hout'
                      exact ⟨z, s', hz, hc', hs', hsec', hst', rfl, by simp [ho', mBase, rec0, hmkE],
                        by simp [hsc', mBase, rec0, hmkE], hhv', hopt', hout'⟩
                    exact ⟨by omega, hle_rend,
                      by rw [hl']; exact hrep',
                      fun p hp => by have := hbounds.2.2 p hp; omega,
                      hopt', hhv',
                      rec0, hrec_fields.1, hrec_fields.2.1, hrec_fields.2.2.1, hrec_fields.2.2.2.1,
                      hrec_fields.2.2.2.2.1, hrec_fields.2.2.2.2.2,
                      by simpa [rec0, hoS_val, hoEv] using hdo, hcomp'⟩
          · -- Non-root OPT name (`octet pos ≠ 0`): `fixed_done` fails with `NameNotRoot`, `opt_present = ok true`.
            have hne1 : (core.num.Usize.saturating_sub oN m.offset != 1#usize) = true := by
              simp only [bne_iff_ne, ne_eq]; intro h; exact hroot (hroot_iff.mp h)
            have hfd : dns_message.ReadMessage.fixed_done { mR with offset := oS, fixed := a2, «have» := 10#usize } fx10 =
                ok (.Err (.Opt .NameNotRoot), mBase) :=
              hfd_prefix _ (by
                simp only [hk41, ↓reduceIte, mR, hsec3u, show (3#usize != 3#usize) = false by decide,
                  Bool.false_eq_true, hspan_len, bind_ok, hne1])
            have hrunE := hrun10_err (.Opt .NameNotRoot) mBase hfd
            have hsec_ne0b : (m.section != 0#usize) = true := by
              simp only [bne_iff_ne, ne_eq]; intro h; exact hsec_ne0 (by simp [h])
            have hlena2 : a2.val.length = 12 := by simp
            have hoptT : dns_message.ReadMessage.opt_present { mBase with stage := .Done, out := some (.Err (.Opt .NameNotRoot)) } = ok true := by
              rw [opt_present_eq]
              simp only [mBase, mR, hsec_ne0b, show (2 : Nat) ≤ (10#usize : Usize).val by decide,
                List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : 0 < a2.val.length),
                List.getElem?_eq_getElem (by omega : 1 < a2.val.length), Option.getD_some] at ha2_opt ⊢
              simp [ha2_opt.1, ha2_opt.2]
            by_cases hcut : eN + 10 + Dns.be16 wire(msg.val) (eN + 8) > msg.val.length
            · simp only [hcut, ↓reduceIte, throw, throwThe, MonadExceptOf.throw]
              exact ⟨tk10, _, by rw [hstep1, hrunE], Or.inl ⟨_, rfl, rfl⟩,
                by rw [hoptT]; simp [show eN + 2 ≤ msg.val.length by omega, hbe41, Dns.RRType.opt]⟩
            · simp only [hcut, ↓reduceIte, hbe41, beq_self_eq_true, hroot, ne_eq, not_false_eq_true,
                show (Dns.octet wire(msg.val) m.offset.val != 0) = true by simp [hroot],
                throw, throwThe, MonadExceptOf.throw]
              exact ⟨tk10, _, by rw [hstep1, hrunE], Or.inl ⟨_, rfl, rfl⟩,
                by rw [hoptT]; simp [Dns.DecodeError.isOptProblem]⟩
        · -- `section ≠ 3` (`OPT` outside Additional): `fixed_done` fails with `OutsideAdditional`, `opt_present = ok true`.
          have hsec_ne3 : m.section != 3#usize := by
            simp only [bne_iff_ne, ne_eq]; intro h; exact hsec3 (by simp [h])
          have hfd : dns_message.ReadMessage.fixed_done { mR with offset := oS, fixed := a2, «have» := 10#usize } fx10 =
              ok (.Err (.Opt .OutsideAdditional), mBase) :=
            hfd_prefix _ (by simp [hk41, mR, hsec_ne3])
          have hrunE := hrun10_err (.Opt .OutsideAdditional) mBase hfd
          have hsec_ne0b : (m.section != 0#usize) = true := by
            simp only [bne_iff_ne, ne_eq]; intro h; exact hsec_ne0 (by simp [h])
          have hlena2 : a2.val.length = 12 := by simp
          have hoptT : dns_message.ReadMessage.opt_present { mBase with stage := .Done, out := some (.Err (.Opt .OutsideAdditional)) } = ok true := by
            rw [opt_present_eq]
            simp only [mBase, mR, hsec_ne0b, show (2 : Nat) ≤ (10#usize : Usize).val by decide,
              List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : 0 < a2.val.length),
              List.getElem?_eq_getElem (by omega : 1 < a2.val.length), Option.getD_some] at ha2_opt ⊢
            simp [ha2_opt.1, ha2_opt.2]
          by_cases hcut : eN + 10 + Dns.be16 wire(msg.val) (eN + 8) > msg.val.length
          · simp only [hcut, ↓reduceIte, throw, throwThe, MonadExceptOf.throw]
            exact ⟨tk10, _, by rw [hstep1, hrunE], Or.inl ⟨_, rfl, rfl⟩,
              by rw [hoptT]; simp [show eN + 2 ≤ msg.val.length by omega, hbe41, Dns.RRType.opt]⟩
          · simp only [hcut, ↓reduceIte, hbe41, beq_self_eq_true]
            by_cases hroot : Dns.octet wire(msg.val) m.offset.val = 0
            · simp only [hroot, ne_eq, not_true_eq_false, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
              cases hdo : Dns.decodeOptions wire(msg.val) (eN + 10 + Dns.be16 wire(msg.val) (eN + 8)) (eN + 10) with
              | error _ =>
                simp only [Bind.bind, Except.bind]
                exact ⟨tk10, _, by rw [hstep1, hrunE], Or.inl ⟨_, rfl, rfl⟩,
                  by rw [hoptT]; simp [show eN + 2 ≤ msg.val.length by omega, hbe41, Dns.RRType.opt]⟩
              | ok opts =>
                simp only [Bind.bind, Except.bind, pure, Except.pure]
                exact ⟨tk10, _, by rw [hstep1, hrunE],
                  fun _ => ⟨_, rfl, rfl, hoptT⟩,
                  fun h => absurd h hsec3, fun h => absurd h hsec3⟩
            · simp only [hroot, ne_eq, not_false_eq_true,
                show (Dns.octet wire(msg.val) m.offset.val != 0) = true by simp [hroot], ↓reduceIte,
                throw, throwThe, MonadExceptOf.throw]
              exact ⟨tk10, _, by rw [hstep1, hrunE], Or.inl ⟨_, rfl, rfl⟩,
                by rw [hoptT]; simp [Dns.DecodeError.isOptProblem]⟩
      · -- Case 2: Non-OPT record (`kind ≠ 41#u16`).
        have hbe_ne41 : Dns.be16 wire(msg.val) eN ≠ Dns.RRType.opt := fun h =>
          hk41 (UScalar.eq_of_val_eq (by rw [hkind_v, h]; rfl))
        have ha2_not_opt : ¬ (a2.val[0]! = 0#u8 ∧ a2.val[1]! = 41#u8) := fun h => hk41 (hkind_41_iff.mp h)
        have hopt_pres : ∀ (mf : RM), mf.opt_seen = m.opt_seen → mf.fixed = a2 →
            dns_message.ReadMessage.opt_present mf = ok m.opt_seen := by
          intro mf hmo hmf
          have hlena2 : a2.val.length = 12 := by simp
          rw [opt_present_eq, hmo, hmf]
          simp only [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : 0 < a2.val.length),
            List.getElem?_eq_getElem (by omega : 1 < a2.val.length), Option.getD_some] at ha2_not_opt ⊢
          by_cases ha0 : a2.val[0]'(by omega) = 0#u8
          · have ha1 : a2.val[1]'(by omega) ≠ 41#u8 := fun h => ha2_not_opt ⟨ha0, h⟩
            simp [ha0, ha1]
          · simp [ha0]
        by_cases hcut : eN + 10 + Dns.be16 wire(msg.val) (eN + 8) > msg.val.length
        · -- Truncated non-OPT RDATA (`rend > msg.length`):
          have hbe_ne41b : (Dns.be16 wire(msg.val) eN == 41) = false := by
            simp only [beq_eq_false_iff_ne]; exact hbe_ne41
          simp only [hcut, ↓reduceIte, throw, throwThe, MonadExceptOf.throw,
            Dns.DecodeError.isOptProblem, Bool.false_or, Dns.RRType.opt, hbe_ne41b,
            Bool.and_false, Bool.or_false]
          have hrd_nz : rdlen ≠ 0#u16 := fun h => by rw [← hrdlen_v, h] at hcut; simp at hcut; omega
          -- `DataRule.new` always returns `ok rNew`.
          have hnew_ex : ∃ rNew, dns_message.DataRule.new kind cls (core.convert.num.FromUsizeU16.from rdlen) oS = ok rNew := by
            by_cases h13 : kind = 13#u16
            · rw [h13]; exact ⟨_, DnsChars.new_chars 13#u16 cls _ oS (Or.inr rfl)⟩
            by_cases h16 : kind = 16#u16
            · rw [h16]; exact ⟨_, DnsChars.new_chars 16#u16 cls _ oS (Or.inl rfl)⟩
            by_cases hA : cls = 1#u16 ∧ kind = 1#u16
            · rw [hA.1, hA.2, DnsRData.dataRule_new_a]; split_ifs <;> exact ⟨_, rfl⟩
            by_cases hAAAA : cls = 1#u16 ∧ kind = 28#u16
            · rw [hAAAA.1, hAAAA.2, DnsRData.dataRule_new_aaaa]; split_ifs <;> exact ⟨_, rfl⟩
            by_cases hWKS : cls = 1#u16 ∧ kind = 11#u16
            · rw [hWKS.1, hWKS.2, DnsRData.dataRule_new_wks]; split_ifs <;> exact ⟨_, rfl⟩
            by_cases hA6 : cls = 1#u16 ∧ kind = 38#u16
            · rw [hA6.1, hA6.2, DnsRData.dataRule_new_a6]; exact ⟨_, rfl⟩
            by_cases hNAPTR : kind = 35#u16
            · rw [hNAPTR, DnsRData.dataRule_new_naptr]; exact ⟨_, rfl⟩
            have hspec := DnsRData.rdata_kind_classify [] [] 0 0 kind cls (le_refl _) h13 h16 hA hAAAA hWKS hA6 hNAPTR
            have hlay_ex : ∃ o, dns_message.rdata_layout kind cls = ok o := by
              cases hspec with
              | «opaque» hl _ => exact ⟨none, hl⟩
              | fixed _ _ _ _ hl _ _ => exact ⟨some _, hl⟩
              | rest _ _ _ hl _ _ => exact ⟨some _, hl⟩
              | nxt hl _ => exact ⟨some _, hl⟩
              | nsec hl _ => exact ⟨some _, hl⟩
              | svcb hl _ => exact ⟨some _, hl⟩
              | tsig hl _ => exact ⟨some _, hl⟩
              | caa hl _ => exact ⟨some _, hl⟩
            obtain ⟨o, ho_lay⟩ := hlay_ex
            rw [DnsRData.dataRule_new_nonchars kind cls _ oS hk41 h13 h16]
            have hc1 : ¬ (cls = 1#u16 ∧ ((kind = 1#u16 ∧ core.convert.num.FromUsizeU16.from rdlen ≠ 4#usize) ∨
                (kind = 28#u16 ∧ core.convert.num.FromUsizeU16.from rdlen ≠ 16#usize) ∨
                (kind = 11#u16 ∧ core.convert.num.FromUsizeU16.from rdlen < 5#usize))) := by
              rintro ⟨hc, ⟨hk, _⟩ | ⟨hk, _⟩ | ⟨hk, _⟩⟩
              · exact hA ⟨hc, hk⟩
              · exact hAAAA ⟨hc, hk⟩
              · exact hWKS ⟨hc, hk⟩
            simp only [hc1, hA6, hNAPTR, ↓reduceIte, ho_lay, bind_ok]
            cases o with
            | none => exact ⟨_, rfl⟩
            | some lay =>
              have htl_ex : ∃ tr, dns_message.TailRule.new lay.tail = ok tr := by
                cases lay.tail <;> exact ⟨_, rfl⟩
              obtain ⟨tr, htr⟩ := htl_ex
              simp only [htr, bind_ok, lift]
              cases Usize.checked_add oS (core.convert.num.FromUsizeU8.from lay.skip) with
              | none => exact ⟨.Err .Length, by simp [core.option.Option.ok_or, Library.result_branch_err,
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]⟩
              | some v =>
                simp only [core.option.Option.ok_or, Library.result_branch_ok, bind_ok, dns_message.NameScan.new]
                exact ⟨_, rfl⟩
          obtain ⟨rNew, hrNew⟩ := hnew_ex
          cases rNew with
          | Err errN =>
            have hfd : dns_message.ReadMessage.fixed_done { mR with offset := oS, fixed := a2, «have» := 10#usize } fx10 =
                ok (.Err errN, mBase) :=
              hfd_prefix _ (by simp [hk41, lift, hrNew, Library.result_branch_err,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual])
            have hrunE := hrun10_err errN mBase hfd
            exact ⟨tk10, { mBase with stage := .Done, out := some (.Err errN) }, by rw [hstep1, hrunE], Or.inl ⟨errN, rfl, rfl⟩,
              hopt_pres { mBase with stage := .Done, out := some (.Err errN) } rfl rfl⟩
          | Ok rule =>
            have hv := DnsRData.dataRule_new_valid kind cls _ oS rule hrNew
            let mData : RM := { mBase with stage := .Data, data := rule }
            have hfd : dns_message.ReadMessage.fixed_done { mR with offset := oS, fixed := a2, «have» := 10#usize } fx10 =
                ok (.Ok (), mData) :=
              hfd_prefix _ (by simp [hk41, lift, hrNew, Library.result_branch_ok, hrd_nz, mData])
            have hstep2 := hrun10_next mData hfd
            obtain ⟨tf, mf, hloop, hoptF, -, -, hfxF, hoffF, houtF⟩ :=
              DnsRData.data_stage_truncated msg.val rest mData tk10 tbl'
                hrep' (fun p hp => by have := hbounds.2.2 p hp; simp [mData, mBase, hoS_val]; omega)
                (by simp [mData, mBase, hoS_val]; omega) rfl ho hv
                (by simp [mData, mBase, hoS_val]; omega)
                (by simp [mData, mBase, rec0, hoEv]; omega) (by simp [mData, mBase, rec0, hoEv]; omega)
                (by simpa [mData, mBase, hoS_val] using hdrop10) htk10_le
            refine ⟨tf, mf, by rw [hstep1, hstep2, hloop], ?_, hopt_pres mf hoptF hfxF⟩
            rcases houtF with ⟨err', hout', hst'⟩ | ⟨hout', hst', htf'⟩
            · exact Or.inl ⟨err', hout', hst'⟩
            · exact Or.inr ⟨hout', Or.inr (Or.inr hst'),
                fun h => by rw [h] at hoffF; simp at hoffF,
                by rw [htf', hrest_val]; simp; omega⟩
        · -- Full non-OPT RDATA (`eN + 10 + rdlen ≤ msg.length`)!
          have hle_rend : eN + 10 + rdlen.val ≤ msg.val.length := by rw [hrdlen_v]; omega
          simp only [hcut, ↓reduceIte, hbe_ne41, beq_iff_eq]
          simp only [← hkind_v, ← hcls_v, ← hrdlen_v]
          have hdrop_split : rest.val.drop tk10.val =
              (msg.val.drop (eN + 10)).take rdlen.val ++ msg.val.drop (eN + 10 + rdlen.val) := by
            rw [hdrop10]; exact (List.take_append_drop rdlen.val (msg.val.drop (eN + 10))).symm.trans
              (by simp [List.drop_drop])
          obtain ⟨rNew, hrNew, hbody⟩ :=
            DnsRData.data_stage_rfc msg.val rest (msg.val.drop (eN + 10 + rdlen.val))
              kind cls rdlen mBase tk10 tbl' (eN + 10 + rdlen.val)
              (by simp [mBase, hoS_val]) hrep'
              (fun p hp => by have := hbounds.2.2 p hp; simp [mBase, hoS_val]; omega)
              (by simp [mBase, hoS_val]; omega) (by simp [mBase, rec0, hoEv]) hle_rend hrend_max
              (by simpa [mBase, hoS_val] using hdrop_split) hs1 hs3 hcnt ho
          simp only [mBase] at hrNew
          have hrr_fields :
              rec0.kind.val = (Dns.bits 16 kind.val).val ∧
              rec0.class.val = (Dns.bits 16 cls.val).val ∧
              rec0.ttl.val = (Dns.bits 32 (Dns.be32 wire(msg.val) (eN + 4))).val := by
            have hk_lt : kind.val < 2 ^ 16 := by simpa using kind.hBounds
            have hc_lt : cls.val < 2 ^ 16 := by simpa using cls.hBounds
            have ht_lt : ttl.val < 2 ^ 32 := by simpa using ttl.hBounds
            exact ⟨by simp [rec0, Dns.bits, Nat.mod_eq_of_lt hk_lt],
              by simp [rec0, Dns.bits, Nat.mod_eq_of_lt hc_lt],
              by simp [rec0, Dns.bits, ← httl_v, Nat.mod_eq_of_lt ht_lt]⟩
          cases rNew with
          | Err errN =>
            obtain ⟨-, hfail_rd⟩ := hbody
            have hfd : dns_message.ReadMessage.fixed_done { mR with offset := oS, fixed := a2, «have» := 10#usize } fx10 =
                ok (.Err errN, mBase) :=
              hfd_prefix _ (by simp [hk41, lift, hrNew, Library.result_branch_err,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual])
            have hrunE := hrun10_err errN mBase hfd
            cases hdrd : Dns.decodeRData wire(msg.val) true tbl' (Dns.rdataFormat kind.val cls.val)
                (eN + 10) (eN + 10 + rdlen.val) with
            | ok v => exact absurd hdrd (by simpa [mBase, hoS_val] using hfail_rd v.1 v.2)
            | error errD =>
              have hbe_ne41b : (Dns.be16 wire(msg.val) eN == 41) = false := by
                simp only [beq_eq_false_iff_ne]; exact hbe_ne41
              simp only [Bind.bind, Except.bind, decodeRData_not_opt_err _ _ _ _ _ _ errD hdrd,
                Bool.false_or, hkind_v, Dns.RRType.opt, hbe_ne41b, Bool.and_false, Bool.or_false]
              exact ⟨tk10, { mBase with stage := .Done, out := some (.Err errN) }, by rw [hstep1, hrunE], Or.inl ⟨errN, rfl, rfl⟩,
                hopt_pres { mBase with stage := .Done, out := some (.Err errN) } rfl rfl⟩
          | Ok rule =>
            obtain ⟨h0_rr, hpos_rr⟩ := hbody
            by_cases hrd0 : rdlen = 0#u16
            · obtain ⟨res0, mFin, hrd_call, hres0⟩ := h0_rr hrd0
              simp only [hk41, ↓reduceIte, mBase, hoS_val] at hres0
              revert hres0
              cases hdrd : Dns.decodeRData wire(msg.val) true tbl' (Dns.rdataFormat kind.val cls.val)
                  (eN + 10) (eN + 10 + rdlen.val) with
              | error errD =>
                rintro ⟨errR, rfl, rfl⟩
                have hfd : dns_message.ReadMessage.fixed_done { mR with offset := oS, fixed := a2, «have» := 10#usize } fx10 =
                    ok (.Err errR, { mBase with stage := .Data, data := rule }) :=
                  hfd_prefix _ (by
                    simp only [hk41, ↓reduceIte, lift, hrNew, bind_ok, Library.result_branch_ok]
                    rw [ite_eq_left hrd0, show ({ mBase with stage := .Data, data := rule } : RM) =
                      { mBase with stage := .Data, data := rule } from rfl, hrd_call]
                    simp [mBase, Library.result_branch_err, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual])
                have hrunE := hrun10_err errR { mBase with stage := .Data, data := rule } hfd
                have hbe_ne41b : (Dns.be16 wire(msg.val) eN == 41) = false := by
                  simp only [beq_eq_false_iff_ne]; exact hbe_ne41
                simp only [Bind.bind, Except.bind, decodeRData_not_opt_err _ _ _ _ _ _ errD hdrd,
                  Bool.false_or, hkind_v, Dns.RRType.opt, hbe_ne41b, Bool.and_false, Bool.or_false]
                exact ⟨tk10, { { mBase with stage := .Data, data := rule } with stage := .Done, out := some (.Err errR) },
                  by rw [hstep1, hrunE], Or.inl ⟨errR, rfl, rfl⟩,
                  hopt_pres { { mBase with stage := .Data, data := rule } with stage := .Done, out := some (.Err errR) } rfl rfl⟩
              | ok vrd =>
                obtain ⟨rd, tbl''⟩ := vrd
                rintro ⟨rfl, hrep'', hcomp⟩
                have hfd : dns_message.ReadMessage.fixed_done { mR with offset := oS, fixed := a2, «have» := 10#usize } fx10 =
                    ok (.Ok (), mFin) :=
                  hfd_prefix _ (by
                    simp only [hk41, ↓reduceIte, lift, hrNew, bind_ok, Library.result_branch_ok]
                    rw [ite_eq_left hrd0, hrd_call]
                    simp [Library.result_branch_ok])
                have hstep2 := hrun10_next mFin hfd
                obtain ⟨z, s', hz, hc', hs', hsec', hst', hl', ho', hsc', hhv', hopt', hout'⟩ := hcomp
                have hrunF : DnsData.runLoop mFin rest tk10 true = ok (tk10, mFin) :=
                  DnsData.loop_out mFin rest tk10 _ hout'
                simp only [Bind.bind, Except.bind, pure, Except.pure]
                have hmkE : oE = DnsRData.mkUsize (eN + 10 + rdlen.val) :=
                  UScalar.eq_of_val_eq (by rw [hoEv, DnsRData.mkUsize_val _ (by omega)])
                have hcomp' : DnsRData.Completed
                    { m with lengths := mFin.lengths, offset := DnsRData.mkUsize (eN + 10 + rdlen.val) }
                    mFin (.Record (DnsRData.secOf m.section.val) rec0) :=
                  ⟨z, s', hz, hc', hs', hsec', hst', rfl, by simp [ho', mBase, rec0, hmkE],
                    by simp [hsc', mBase, rec0, hmkE], hhv', hopt', hout'⟩
                refine ⟨tk10, mFin, by rw [hstep1, hstep2, hrunF],
                  by rw [htk10_val, hrd0]; simp; omega, hle_rend,
                  by rw [hl']; exact hrep'',
                  ?_, hopt', hhv',
                  rec0, hrr_fields.1, hrr_fields.2.1, hrr_fields.2.2, hk41, hcomp'⟩
                exact decodeRData_prior wire(msg.val) true tbl' (Dns.rdataFormat kind.val cls.val)
                  (eN + 10) (eN + 10 + rdlen.val) (by omega) (by omega)
                  (fun p hp => by have := hbounds.2.2 p hp; omega) rd tbl'' hdrd
            · obtain ⟨tf, mf, hloop, hres_pos⟩ := hpos_rr hrd0
              simp only [hk41, ↓reduceIte, mBase, hoS_val] at hres_pos
              let mData : RM := { mBase with stage := .Data, data := rule }
              have hfd : dns_message.ReadMessage.fixed_done { mR with offset := oS, fixed := a2, «have» := 10#usize } fx10 =
                  ok (.Ok (), mData) :=
                hfd_prefix _ (by simp [hk41, lift, hrNew, Library.result_branch_ok, hrd0, mData])
              have hstep2 := hrun10_next mData hfd
              revert hres_pos
              cases hdrd : Dns.decodeRData wire(msg.val) true tbl' (Dns.rdataFormat kind.val cls.val)
                  (eN + 10) (eN + 10 + rdlen.val) with
              | error errD =>
                rintro ⟨err', hout', hst', hopt', -, -, hfx'⟩
                have hbe_ne41b : (Dns.be16 wire(msg.val) eN == 41) = false := by
                  simp only [beq_eq_false_iff_ne]; exact hbe_ne41
                simp only [Bind.bind, Except.bind, decodeRData_not_opt_err _ _ _ _ _ _ errD hdrd,
                  Bool.false_or, hkind_v, Dns.RRType.opt, hbe_ne41b, Bool.and_false, Bool.or_false]
                exact ⟨tf, mf, by rw [hstep1, hstep2, hloop], Or.inl ⟨err', hout', hst'⟩,
                  hopt_pres mf hopt' hfx'⟩
              | ok vrd =>
                obtain ⟨rd, tbl''⟩ := vrd
                rintro ⟨htf, L', hrep'', hcomp⟩
                simp only [Bind.bind, Except.bind, pure, Except.pure]
                have hmkE : oE = DnsRData.mkUsize (eN + 10 + rdlen.val) :=
                  UScalar.eq_of_val_eq (by rw [hoEv, DnsRData.mkUsize_val _ (by omega)])
                obtain ⟨z, s', hz, hc', hs', hsec', hst', hl', ho', hsc', hhv', hopt', hout'⟩ := hcomp
                have hcomp' : DnsRData.Completed
                    { m with lengths := mf.lengths, offset := DnsRData.mkUsize (eN + 10 + rdlen.val) }
                    mf (.Record (DnsRData.secOf m.section.val) rec0) :=
                  ⟨z, s', hz, hc', hs', hsec', hst', rfl, by simp [ho', mBase, rec0, hmkE],
                    by simp [hsc', mBase, rec0, hmkE], hhv', hopt', hout'⟩
                refine ⟨tf, mf, by rw [hstep1, hstep2, hloop],
                  by omega, hle_rend,
                  by rw [hl']; exact hrep'',
                  decodeRData_prior wire(msg.val) true tbl' (Dns.rdataFormat kind.val cls.val)
                    (eN + 10) (eN + 10 + rdlen.val) (by omega) (by omega)
                    (fun p hp => by have := hbounds.2.2 p hp; omega) rd tbl'' hdrd,
                  hopt', hhv',
                  rec0, hrr_fields.1, hrr_fields.2.1, hrr_fields.2.2, hk41, hcomp'⟩

/-! ## Short and empty headers (`msg.val.length < 12`) -/

theorem header_stage_empty (msg : Slice U8) (h0 : msg.val.length = 0) :
    ∃ p0, dns_message.Message.parser = ok p0 ∧
      dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run p0 msg = ok (0#usize, p0) ∧
      dns_message.ReadMessage.Insts.Fictionet_codecMachineSourceResultFedEventError.next p0 = ok (none, p0) ∧
      dns_message.ReadMessage.Insts.Fictionet_codecParseParseEventError.end p0 = ok (.Ok (), p0) ∧
      dns_message.ReadMessage.opt_present p0 = ok false := by
  obtain ⟨p0, hp0, hp0_eq⟩ : ∃ p0 : RM, dns_message.Message.parser = ok p0 ∧
      p0.offset = 0#usize ∧ p0.stage = .Header ∧ p0.section = 0#usize ∧
      p0.have = 0#usize ∧ p0.opt_seen = false ∧ p0.out = none := by
    unfold dns_message.Message.parser dns_message.NameScan.new
    simp only [bind_ok]
    exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨hoff, hst, hsec, hhv, hopt, hout⟩ := hp0_eq
  have hnil : msg.val = [] := List.eq_nil_of_length_eq_zero h0
  have hfull : dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.full p0 = ok false := by
    simp [dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.full, hst, hout]
  have hget0 : core.slice.Slice.get (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
      msg { start := 0#usize } = ok (some msg) := by
    have := DnsData.get_from msg 0#usize (by simp)
    have hd : Slice.drop msg 0#usize = msg := by apply Slice.ext; simp [Slice.drop]
    rwa [hd] at this
  have hg0 : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice U8) msg 0#usize = ok none := by
    simp [core.slice.Slice.get, Slice.getElem?_Usize_eq, hnil]
  have hrf0 : dns_message.ReadMessage.run_fixed p0 msg = ok (0#usize, p0) := by
    unfold dns_message.ReadMessage.run_fixed
    have hgt : core.slice.Slice.get (core.slice.index.SliceIndexRangeToUsizeSlice U8)
        msg { «end» := 12#usize } = ok none := by
      simp [core.slice.Slice.get, core.slice.index.SliceIndexRangeToUsizeSlice.get, Slice.length, h0]
    simp [dns_message.ReadMessage.fixed_size, hst, hhv, hgt]
  have hrun : dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run p0 msg = ok (0#usize, p0) := by
    unfold dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run
    rw [dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run_loop]
    simp [hfull, hget0, dns_message.ReadMessage.run_stage, hst, hrf0, hg0, lift]
    have hsat : core.num.Usize.saturating_add 0#usize 0#usize = 0#usize := by
      apply UScalar.eq_of_val_eq
      simp [core.num.Usize.saturating_add_val_eq, UScalar.max_USize_eq]
    rw [hsat, dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run_loop]; simp
  refine ⟨p0, hp0, hrun, ?_, ?_, ?_⟩
  · unfold dns_message.ReadMessage.Insts.Fictionet_codecMachineSourceResultFedEventError.next
    cases p0; simp at hout; subst hout; rfl
  · unfold dns_message.ReadMessage.Insts.Fictionet_codecParseParseEventError.end
    simp [hoff]
  · rw [opt_present_eq]; simp [hopt, hsec]

theorem header_stage_short (msg : Slice U8) (hpos : 0 < msg.val.length) (h12 : msg.val.length < 12) :
    ∃ p0 tf p1, dns_message.Message.parser = ok p0 ∧
      dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run p0 msg = ok (tf, p1) ∧
      tf.val = msg.val.length ∧
      dns_message.ReadMessage.Insts.Fictionet_codecMachineSourceResultFedEventError.next p1 = ok (none, p1) ∧
      dns_message.ReadMessage.Insts.Fictionet_codecParseParseEventError.end p1 =
        ok (.Err (.Shape .Cut), { p1 with stage := .Done }) ∧
      dns_message.ReadMessage.opt_present { p1 with stage := .Done } = ok false := by
  obtain ⟨p0, hp0, hp0_eq⟩ : ∃ p0 : RM, dns_message.Message.parser = ok p0 ∧
      p0.offset = 0#usize ∧ p0.stage = .Header ∧ p0.section = 0#usize ∧
      p0.have = 0#usize ∧ p0.opt_seen = false ∧ p0.out = none := by
    unfold dns_message.Message.parser dns_message.NameScan.new
    simp only [bind_ok]
    exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨hoff, hst, hsec, hhv, hopt, hout⟩ := hp0_eq
  obtain ⟨tf, of, hf, fxf, htfv, hofv, -, -, -, hloop⟩ :=
    fixed_short_loop msg 12 msg.val p0 0#usize (Or.inl ⟨hst, rfl⟩) hout
      (by rw [hhv]; simp; omega) (by rw [hoff]; simp)
      (by simp) (by simp)
  let p1 : RM := { p0 with offset := of, fixed := fxf, «have» := hf }
  have hof_ne0 : of ≠ 0#usize := fun h => by
    have := congrArg UScalar.val h; rw [hofv, hoff] at this
    change 0 + msg.val.length = 0 at this; omega
  refine ⟨p0, tf, p1, hp0, ?_, by simpa using htfv, ?_, ?_, ?_⟩
  · unfold dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run; exact hloop
  · unfold dns_message.ReadMessage.Insts.Fictionet_codecMachineSourceResultFedEventError.next
    simp [p1, hout, core.option.Option.take]
  · unfold dns_message.ReadMessage.Insts.Fictionet_codecParseParseEventError.end
    simp [p1, hof_ne0, hst, core.convert.IntoFrom.into,
      dns_message.Error.Insts.CoreConvertFromFlaw.from]
  · rw [opt_present_eq]; simp [p1, hopt, hsec]

/-! ## Whole-message driver & section loops -/

abbrev ParseState :=
  Usize × RM × List dns_message.Event × Option dns_message.Error × Bool

def parseStep (msg : Slice U8) (st : ParseState) (_ : Nat) : Result ParseState :=
  if st.2.2.2.2 then ok st
  else do
    let (t, p1) ← dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run
      st.2.1 (Slice.drop msg st.1)
    let pos1 := core.num.Usize.saturating_add st.1 t
    let (ev, p2) ←
      dns_message.ReadMessage.Insts.Fictionet_codecMachineSourceResultFedEventError.next p1
    match ev with
    | some (.Ok (.More e)) => ok (pos1, p2, st.2.2.1 ++ [e], none, false)
    | some (.Ok (.Last e)) => ok (pos1, p2, st.2.2.1 ++ [e], none, true)
    | some (.Err err) => ok (pos1, p2, st.2.2.1, some err, true)
    | none =>
      let (rEnd, p3) ←
        dns_message.ReadMessage.Insts.Fictionet_codecParseParseEventError.end p2
      match rEnd with
      | .Ok () => ok (pos1, p3, st.2.2.1, none, true)
      | .Err err => ok (pos1, p3, st.2.2.1, some err, true)

theorem fold_stopped (msg : Slice U8) : ∀ (l : List Nat) (st : ParseState),
    st.2.2.2.2 = true → List.foldlM (parseStep msg) st l = ok st := by
  intro l; induction l with
  | nil => intro st _; rfl
  | cons _ ls ih =>
    intro st hst
    rw [List.foldlM_cons, parseStep, ite_eq_left hst, bind_tc_ok]
    exact ih st hst

theorem fold_step_cons (msg : Slice U8) (x : Nat) (xs : List Nat) (st st1 : ParseState)
    (hstep : parseStep msg st x = ok st1) :
    List.foldlM (parseStep msg) st (x :: xs) = List.foldlM (parseStep msg) st1 xs := by
  rw [List.foldlM_cons, hstep, bind_tc_ok]

/-- Helper for `ReadMessage::next` clearing `out`. -/
theorem next_some (p : RM) (v : core.result.Result (fictionet_codec.parse.Fed dns_message.Event) dns_message.Error)
    (ho : p.out = some v) :
    dns_message.ReadMessage.Insts.Fictionet_codecMachineSourceResultFedEventError.next p =
      ok (some v, { p with out := none }) := by
  unfold dns_message.ReadMessage.Insts.Fictionet_codecMachineSourceResultFedEventError.next
  simp [ho, core.option.Option.take]

theorem next_none (p : RM) (ho : p.out = none) :
    dns_message.ReadMessage.Insts.Fictionet_codecMachineSourceResultFedEventError.next p =
      ok (none, p) := by
  unfold dns_message.ReadMessage.Insts.Fictionet_codecMachineSourceResultFedEventError.next
  cases p; simp at ho; subst ho; rfl

theorem end_cut (p : RM) (hoff : p.offset ≠ 0#usize)
    (hst : p.stage = .Header ∨ p.stage = .Name ∨ p.stage = .Question ∨ p.stage = .Record ∨ p.stage = .Data) :
    dns_message.ReadMessage.Insts.Fictionet_codecParseParseEventError.end p =
      ok (.Err (.Shape .Cut), { p with stage := .Done }) := by
  unfold dns_message.ReadMessage.Insts.Fictionet_codecParseParseEventError.end
  rcases hst with h | h | h | h | h <;>
    simp [hoff, h, core.convert.IntoFrom.into, dns_message.Error.Insts.CoreConvertFromFlaw.from]

/-- Invariant describing an active parser state ready to read the next item
at `(sec, c0, c1, c2, c3)` with `sec ∈ {0, 1, 2, 3}` (or `stage = .Done` when all remaining counts are 0). -/
def Ready (msg : Slice U8) (m : RM) (tbl : Dns.Table) (pos : Usize) (sec : Nat)
    (c0 c1 c2 c3 : Nat) (optSeen : Bool) : Prop :=
  m.offset = pos ∧
  12 ≤ pos.val ∧ pos.val ≤ msg.val.length ∧
  DnsRData.TableRep m.lengths tbl ∧
  DnsRData.Prior tbl pos.val ∧
  m.counts.val = [DnsRData.mkU16 c0, DnsRData.mkU16 c1, DnsRData.mkU16 c2, DnsRData.mkU16 c3] ∧
  c0 < 2 ^ 16 ∧ c1 < 2 ^ 16 ∧ c2 < 2 ^ 16 ∧ c3 < 2 ^ 16 ∧
  m.opt_seen = optSeen ∧
  m.have = 0#usize ∧
  m.out = none ∧
  m.section.val = sec ∧
  (if sec = 4 then m.stage = .Done
   else sec < 4 ∧ m.stage = .Name ∧ (m.counts.val[sec]!).val ≠ 0 ∧
     m.scan = ⟨.Ok false, pos, 0#u8, 0#u8, none, 0#usize, .Allowed⟩)

theorem Ready.next_stage {msg : Slice U8} {m : RM} {tbl : Dns.Table} {pos : Usize}
    {sec c0 c1 c2 c3 : Nat} {optSeen : Bool} (ready : Ready msg m tbl pos sec c0 c1 c2 c3 optSeen) :
    if sec = 4 then m.stage = .Done
    else sec < 4 ∧ m.stage = .Name ∧ (m.counts.val[sec]!).val ≠ 0 ∧
      m.scan = ⟨.Ok false, pos, 0#u8, 0#u8, none, 0#usize, .Allowed⟩ := by
  unfold Ready at ready
  iterate 14 (replace ready := ready.2)
  exact ready

theorem Ready.counts_eq {msg : Slice U8} {m : RM} {tbl : Dns.Table} {pos : Usize}
    {sec c0 c1 c2 c3 : Nat} {optSeen : Bool} (ready : Ready msg m tbl pos sec c0 c1 c2 c3 optSeen) :
    m.counts.val = [DnsRData.mkU16 c0, DnsRData.mkU16 c1, DnsRData.mkU16 c2, DnsRData.mkU16 c3] := by
  obtain ⟨_, _, _, _, _, counts, _⟩ := ready
  exact counts

theorem mkU16_val (n : Nat) (h : n < 2 ^ 16) : (DnsRData.mkU16 n).val = n := by
  unfold DnsRData.mkU16
  simp [UScalar.val, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 65536)]

/-- Predicate matching the events emitted for questions against `List Dns.Question`. -/
def QuestionsMatch (msg : Slice U8) : List dns_message.Event → List Dns.Question → Prop
  | [], [] => True
  | .Question qev :: evs, q :: qs =>
      qev.kind.val = q.qtype.val ∧ qev.class.val = q.qclass.val ∧
      qev.name.wire.start.val < qev.name.wire.end.val ∧
      qev.name.wire.end.val + 4 ≤ msg.val.length ∧
      (∃ tbl tbl', Dns.decodeQuestion wire(msg.val) tbl qev.name.wire.start.val =
        .ok (q, qev.name.wire.end.val + 4, tbl')) ∧
      QuestionsMatch msg evs qs
  | _, _ => False

/-- Predicate matching the events emitted for records in section `sec` against `List Dns.AdditionalRecord`. -/
def RecordsMatch (msg : Slice U8) (sec : dns_message.Section) :
    List dns_message.Event → List Dns.AdditionalRecord → Prop
  | [], [] => True
  | .Record s rec :: evs, .rr r :: rs =>
      s = sec ∧ rec.kind ≠ 41#u16 ∧
      rec.kind.val = r.type.val ∧ rec.class.val = r.rclass.val ∧ rec.ttl.val = r.ttlRaw.val ∧
      RecordsMatch msg sec evs rs
  | .Record s rec :: evs, .opt o :: rs =>
      s = sec ∧ sec = .Additional ∧ rec.kind = 41#u16 ∧
      rec.class.val = o.udpPayloadSize.val ∧
      rec.ttl.val / 2 ^ 24 % 256 = o.extendedRcode.val ∧
      rec.ttl.val / 2 ^ 16 % 256 = o.version.val ∧
      (rec.ttl.val / 2 ^ 15 % 2 == 1) = o.dnssecOk ∧
      rec.ttl.val % 2 ^ 15 = o.z.val ∧
      Dns.decodeOptions wire(msg.val) rec.data.end.val rec.data.start.val = .ok o.options ∧
      RecordsMatch msg sec evs rs
  | _, _ => False

theorem questionsMatch_append (msg : Slice U8) : ∀ evs1 qs1 evs2 qs2,
    QuestionsMatch msg evs1 qs1 → QuestionsMatch msg evs2 qs2 →
    QuestionsMatch msg (evs1 ++ evs2) (qs1 ++ qs2) := by
  intro evs1; induction evs1 with
  | nil => intro qs1 _ _ h1 h2; cases qs1 <;> simp [QuestionsMatch] at h1 ⊢; exact h2
  | cons e es ih =>
    intro qs1 evs2 qs2 h1 h2
    cases e <;> cases qs1 <;> simp [QuestionsMatch] at h1 ⊢
    exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, ih _ _ _ h1.2.2.2.2.2 h2⟩

theorem recordsMatch_append (msg : Slice U8) (sec : dns_message.Section) : ∀ evs1 rs1 evs2 rs2,
    RecordsMatch msg sec evs1 rs1 → RecordsMatch msg sec evs2 rs2 →
    RecordsMatch msg sec (evs1 ++ evs2) (rs1 ++ rs2) := by
  intro evs1; induction evs1 with
  | nil => intro rs1 _ _ h1 h2; cases rs1 <;> simp [RecordsMatch] at h1 ⊢; exact h2
  | cons e es ih =>
    intro rs1 evs2 rs2 h1 h2
    cases e <;> cases rs1 <;> simp [RecordsMatch] at h1 ⊢
    rename_i s rec r rs
    cases r with
    | rr rr =>
      simp [RecordsMatch] at h1 ⊢
      exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, ih _ _ _ h1.2.2.2.2.2 h2⟩
    | opt o =>
      simp [RecordsMatch] at h1 ⊢
      exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1,
        h1.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.1, ih _ _ _ h1.2.2.2.2.2.2.2.2.2 h2⟩

local instance : DecidableEq dns_message.Stage := fun a b => by
  cases a <;> cases b <;> first | exact isTrue rfl | exact isFalse (fun h => by cases h)

/-- From `DnsRData.Completed`, unpack the post-`next` state into `Ready` (or stopped). -/
theorem completed_to_next (msg : Slice U8) (m m' : RM) (ev : dns_message.Event)
    (tbl' : Dns.Table) (pos' : Usize) (c0 c1 c2 c3 : Nat) (optSeen : Bool)
    (hc0 : c0 < 2 ^ 16) (hc1 : c1 < 2 ^ 16) (hc2 : c2 < 2 ^ 16) (hc3 : c3 < 2 ^ 16)
    (hcs : m.counts.val = [DnsRData.mkU16 c0, DnsRData.mkU16 c1, DnsRData.mkU16 c2, DnsRData.mkU16 c3])
    (h12 : 12 ≤ pos'.val) (hle : pos'.val ≤ msg.val.length)
    (_hmax : msg.val.length + 65600 ≤ Usize.max)
    (hrep' : DnsRData.TableRep m'.lengths tbl') (hprior' : DnsRData.Prior tbl' pos'.val)
    (hcomp : DnsRData.Completed { m with lengths := m'.lengths, offset := pos', opt_seen := optSeen } m' ev)
    (hsec_lt : m.section.val < 4)
    (hcnt_pos : (m.counts.val[m.section.val]!).val ≠ 0) :
    let m2 := { m' with out := none }
    let c0' := if m.section.val = 0 then c0 - 1 else c0
    let c1' := if m.section.val = 1 then c1 - 1 else c1
    let c2' := if m.section.val = 2 then c2 - 1 else c2
    let c3' := if m.section.val = 3 then c3 - 1 else c3
    let rem0 := (m.section.val ≤ 0 ∧ c0' ≠ 0) ∨ (m.section.val ≤ 1 ∧ c1' ≠ 0) ∨
      (m.section.val ≤ 2 ∧ c2' ≠ 0) ∨ (m.section.val ≤ 3 ∧ c3' ≠ 0)
    (dns_message.ReadMessage.Insts.Fictionet_codecMachineSourceResultFedEventError.next m' =
      ok (some (.Ok (if m'.stage = .Done then .Last ev else .More ev)), m2)) ∧
    (m'.stage = .Done ↔ ¬ rem0) ∧
    (m'.stage = .Done → m2.opt_seen = optSeen ∧ m2.have = 0#usize ∧ m2.offset = pos' ∧
      dns_message.ReadMessage.opt_present m2 = ok optSeen) ∧
    (m'.stage ≠ .Done →
      Ready msg m2 tbl' pos' m2.section.val c0' c1' c2' c3' optSeen ∧
      (m.section.val ≤ m2.section.val) ∧
      (∀ k, m.section.val ≤ k → k < m2.section.val →
        (if k = 0 then c0' else if k = 1 then c1' else if k = 2 then c2' else c3') = 0)) := by
  obtain ⟨z, s', hz, hcs', hsz, hsec', hst', hl', ho', hsc', hhv', hopt', hout'⟩ := hcomp
  simp only at hz hcs' hsz hsec' hst' hl' ho' hsc' hhv' hopt' hout'
  have hnext0 := next_some m' _ hout'
  have hstage_iff : m'.stage = .Done ↔ 4 ≤ s'.val := by
    rw [hst']; by_cases h4 : 4 ≤ s'.val <;> simp [h4]
  have hnext : dns_message.ReadMessage.Insts.Fictionet_codecMachineSourceResultFedEventError.next m' =
      ok (some (.Ok (if m'.stage = .Done then .Last ev else .More ev)), { m' with out := none }) := by
    rw [hnext0]; by_cases h4 : 4 ≤ s'.val <;> simp [h4, hstage_iff]
  have hcs_new : m'.counts.val =
      [DnsRData.mkU16 (if m.section.val = 0 then c0 - 1 else c0),
       DnsRData.mkU16 (if m.section.val = 1 then c1 - 1 else c1),
       DnsRData.mkU16 (if m.section.val = 2 then c2 - 1 else c2),
       DnsRData.mkU16 (if m.section.val = 3 then c3 - 1 else c3)] := by
    rw [hcs', hcs]
    have hsec_cases : m.section.val = 0 ∨ m.section.val = 1 ∨ m.section.val = 2 ∨ m.section.val = 3 := by omega
    rcases hsec_cases with hs0 | hs1 | hs2 | hs3
    · rw [hs0] at hz hcnt_pos ⊢; simp [hcs, mkU16_val c0 hc0] at hz hcnt_pos
      have hz_eq : z = DnsRData.mkU16 (c0 - 1) :=
        UScalar.eq_of_val_eq (by rw [hz, mkU16_val (c0 - 1) (by omega)])
      simp [hz_eq]
    · rw [hs1] at hz hcnt_pos ⊢; simp [hcs, mkU16_val c1 hc1] at hz hcnt_pos
      have hz_eq : z = DnsRData.mkU16 (c1 - 1) :=
        UScalar.eq_of_val_eq (by rw [hz, mkU16_val (c1 - 1) (by omega)])
      simp [hz_eq]
    · rw [hs2] at hz hcnt_pos ⊢; simp [hcs, mkU16_val c2 hc2] at hz hcnt_pos
      have hz_eq : z = DnsRData.mkU16 (c2 - 1) :=
        UScalar.eq_of_val_eq (by rw [hz, mkU16_val (c2 - 1) (by omega)])
      simp [hz_eq]
    · rw [hs3] at hz hcnt_pos ⊢; simp [hcs, mkU16_val c3 hc3] at hz hcnt_pos
      have hz_eq : z = DnsRData.mkU16 (c3 - 1) :=
        UScalar.eq_of_val_eq (by rw [hz, mkU16_val (c3 - 1) (by omega)])
      simp [hz_eq]
  have hge := DnsRData.nextSection_ge m'.counts m.section.val
  have hall0 := DnsRData.nextSection_zero_between m'.counts m.section.val
  have hnz_sec := DnsRData.nextSection_nz m'.counts m.section.val
  have hc0' : (if m.section.val = 0 then c0 - 1 else c0) < 2 ^ 16 := by split_ifs <;> omega
  have hc1' : (if m.section.val = 1 then c1 - 1 else c1) < 2 ^ 16 := by split_ifs <;> omega
  have hc2' : (if m.section.val = 2 then c2 - 1 else c2) < 2 ^ 16 := by split_ifs <;> omega
  have hc3' : (if m.section.val = 3 then c3 - 1 else c3) < 2 ^ 16 := by split_ifs <;> omega
  have hrem_iff : (m'.stage = .Done) ↔
      ¬ ((m.section.val ≤ 0 ∧ (if m.section.val = 0 then c0 - 1 else c0) ≠ 0) ∨
         (m.section.val ≤ 1 ∧ (if m.section.val = 1 then c1 - 1 else c1) ≠ 0) ∨
         (m.section.val ≤ 2 ∧ (if m.section.val = 2 then c2 - 1 else c2) ≠ 0) ∨
         (m.section.val ≤ 3 ∧ (if m.section.val = 3 then c3 - 1 else c3) ≠ 0)) := by
    rw [hstage_iff, hsz]
    constructor
    · intro h4
      rintro (⟨h0, hne⟩ | ⟨h1, hne⟩ | ⟨h2, hne⟩ | ⟨h3, hne⟩)
      · have := hall0 0 (by omega) (by omega); rw [hcs_new] at this
        have := congrArg UScalar.val this; simp [mkU16_val _ hc0'] at this; exact hne this
      · have := hall0 1 (by omega) (by omega); rw [hcs_new] at this
        have := congrArg UScalar.val this; simp [mkU16_val _ hc1'] at this; exact hne this
      · have := hall0 2 (by omega) (by omega); rw [hcs_new] at this
        have := congrArg UScalar.val this; simp [mkU16_val _ hc2'] at this; exact hne this
      · have := hall0 3 (by omega) (by omega); rw [hcs_new] at this
        have := congrArg UScalar.val this; simp [mkU16_val _ hc3'] at this; exact hne this
    · intro hnone
      by_contra hlt
      have hlt4 : DnsRData.nextSection m'.counts m.section.val < 4 := by omega
      have hnz := hnz_sec hlt4
      rw [hcs_new] at hnz
      have hcases : DnsRData.nextSection m'.counts m.section.val = 0 ∨
          DnsRData.nextSection m'.counts m.section.val = 1 ∨
          DnsRData.nextSection m'.counts m.section.val = 2 ∨
          DnsRData.nextSection m'.counts m.section.val = 3 := by omega
      apply hnone
      rcases hcases with heq | heq | heq | heq
      · rw [heq] at hnz hge; left; refine ⟨by omega, fun h0 => hnz ?_⟩
        apply UScalar.eq_of_val_eq; simp [h0, mkU16_val 0 (by decide)]
      · rw [heq] at hnz hge; right; left; refine ⟨by omega, fun h0 => hnz ?_⟩
        apply UScalar.eq_of_val_eq; simp [h0, mkU16_val 0 (by decide)]
      · rw [heq] at hnz hge; right; right; left; refine ⟨by omega, fun h0 => hnz ?_⟩
        apply UScalar.eq_of_val_eq; simp [h0, mkU16_val 0 (by decide)]
      · rw [heq] at hnz hge; right; right; right; refine ⟨by omega, fun h0 => hnz ?_⟩
        apply UScalar.eq_of_val_eq; simp [h0, mkU16_val 0 (by decide)]
  refine ⟨hnext, hrem_iff, ?_, ?_⟩
  · intro hdone
    refine ⟨hopt', hhv', ho', ?_⟩
    rw [opt_present_eq]; simp [hopt', hhv']
  · intro hndone
    have hlt4 : s'.val < 4 := by
      have : ¬ (4 ≤ s'.val) := fun h => hndone (hstage_iff.mpr h)
      omega
    have hsn : m'.stage = .Name := by rw [hst']; simp [show ¬ (4 ≤ s'.val) by omega]
    have hnz : (m'.counts.val[s'.val]!).val ≠ 0 := by
      have := hnz_sec (by rw [← hsz]; exact hlt4)
      rw [← hsz] at this
      intro h0; exact this (UScalar.eq_of_val_eq (by simpa using h0))
    refine ⟨⟨ho', h12, hle, hrep', hprior', hcs_new, hc0', hc1', hc2', hc3',
      hopt', hhv', rfl, rfl, ?_⟩, by simp [hsec', hsz]; exact hge, ?_⟩
    · simp only [show m'.section.val ≠ 4 by rw [hsec']; omega, ↓reduceIte]
      exact ⟨by rw [hsec']; exact hlt4, hsn, by rw [hsec']; exact hnz, by rw [hsc']⟩
    · intro k hk1 hk2
      have h0 := hall0 k hk1 (by simp only [hsec', hsz] at hk2; exact hk2)
      rw [hcs_new] at h0
      have h0v := congrArg UScalar.val h0
      have hk_lt4 : k < 4 := by simp only [hsec'] at hk2; omega
      have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases hk_cases with rfl | rfl | rfl | rfl
      · simpa [mkU16_val _ hc0'] using h0v
      · simpa [mkU16_val _ hc1'] using h0v
      · simpa [mkU16_val _ hc2'] using h0v
      · simpa [mkU16_val _ hc3'] using h0v

/-- Question-section loop: runs `k` questions from `sec = 0`, matching `Dns.decodeQuestions`. -/
theorem questions_loop (msg : Slice U8) (hmax : msg.val.length + 65600 ≤ Usize.max) :
    ∀ (k : Nat) (l : List Nat) (pos : Usize) (m : RM) (tbl : Dns.Table) (evs : List dns_message.Event)
      (c1 c2 c3 : Nat),
      k < 2 ^ 16 → c1 < 2 ^ 16 → c2 < 2 ^ 16 → c3 < 2 ^ 16 →
      msg.val.length - pos.val + 1 ≤ l.length →
      (k > 0 → Ready msg m tbl pos 0 k c1 c2 c3 false) →
      match Dns.decodeQuestions wire(msg.val) k tbl pos.val with
      | .error _ =>
        k > 0 →
        ∃ posF pF evsF errF,
          List.foldlM (parseStep msg) (pos, m, evs, none, false) l =
            ok (posF, pF, evs ++ evsF, some errF, true) ∧
          dns_message.ReadMessage.opt_present pF = ok false ∧
          (∀ e ∈ evsF, match e with | .Question _ => True | _ => False) ∧
          evsF.length < k
      | .ok (qs, e, tbl') =>
        (k = 0 → qs = [] ∧ e = pos.val ∧ tbl' = tbl) ∧
        (k > 0 →
          pos.val + 5 * k ≤ e ∧ e ≤ msg.val.length ∧
          ∃ lRem evsQ posE mE,
            evsQ.length = k ∧ QuestionsMatch msg evsQ qs ∧
            (∀ qev rest, evsQ = .Question qev :: rest → qev.name.wire.start.val = pos.val) ∧
            posE.val = e ∧
            ((c1 = 0 ∧ c2 = 0 ∧ c3 = 0 ∧
              List.foldlM (parseStep msg) (pos, m, evs, none, false) l =
                ok (posE, mE, evs ++ evsQ, none, true) ∧
              dns_message.ReadMessage.opt_present mE = ok false) ∨
             ((c1 > 0 ∨ c2 > 0 ∨ c3 > 0) ∧
              msg.val.length - e + 1 ≤ lRem.length ∧
              List.foldlM (parseStep msg) (pos, m, evs, none, false) l =
                List.foldlM (parseStep msg) (posE, mE, evs ++ evsQ, none, false) lRem ∧
              ∃ secNext, 1 ≤ secNext ∧ secNext ≤ 3 ∧
                (c1 > 0 → secNext = 1) ∧
                (c1 = 0 → c2 > 0 → secNext = 2) ∧
                (c1 = 0 → c2 = 0 → c3 > 0 → secNext = 3) ∧
                Ready msg mE tbl' posE secNext 0 c1 c2 c3 false))) := by
  intro k; induction k with
  | zero =>
    intro l pos m tbl evs c1 c2 c3 _ _ _ _ _ _
    simp [Dns.decodeQuestions, pure, Except.pure]
  | succ k ih =>
    intro l pos m tbl evs c1 c2 c3 hk hc1 hc2 hc3 hfuel hready_pos
    have hready := hready_pos (by omega)
    obtain ⟨hoff, h12, hle, hrep, hprior, hcs, -, -, -, -, hopt, hhv, ho, hsec0, hstage⟩ := hready
    simp only [show (0 : Nat) ≠ 4 by decide, ↓reduceIte] at hstage
    obtain ⟨-, hstN, hcnt0, hscan⟩ := hstage
    have hsecU : m.section = 0#usize := UScalar.eq_of_val_eq hsec0
    have hcntU : m.counts.val[0]! ≠ 0#u16 := fun h => hcnt0 (by rw [h]; rfl)
    cases l with
    | nil => simp at hfuel
    | cons x ls =>
      obtain ⟨tq, m1, hrun, hstep⟩ := question_step msg m tbl hrep (by rw [hoff]; exact hprior)
        (by rw [hoff]; exact h12) (by rw [hoff]; exact hle) hmax hstN hsecU hcntU
        (by rw [hoff]; exact hscan) hhv hopt ho
      rw [hoff] at hrun hstep
      unfold Dns.decodeQuestions
      revert hstep
      cases hdq : Dns.decodeQuestion wire(msg.val) tbl pos.val with
      | error errQ =>
        rintro ⟨hopt1, hsec1, hfail⟩
        simp only [Bind.bind, Except.bind]
        intro _
        rcases hfail with ⟨err, hout1, hst1⟩ | ⟨hout1, hstage1, hoff1_ne0, hpos1_eq⟩
        · have hstep0 : parseStep msg (pos, m, evs, none, false) x =
              ok (core.num.Usize.saturating_add pos tq, { m1 with out := none }, evs, some err, true) := by
            simp [parseStep, hrun, bind_tc_ok, next_some m1 (.Err err) hout1]
          rw [fold_step_cons msg x ls _ _ hstep0, fold_stopped msg ls _ rfl]
          refine ⟨core.num.Usize.saturating_add pos tq, { m1 with out := none }, [], err, by simp, ?_, (fun _ h => by cases h), by simp⟩
          rw [opt_present_eq]; simp [hopt1, hsec1]
        · have hstep0 : parseStep msg (pos, m, evs, none, false) x =
              ok (core.num.Usize.saturating_add pos tq, { m1 with stage := .Done }, evs, some (.Shape .Cut), true) := by
            simp [parseStep, hrun, bind_tc_ok, next_none m1 hout1,
              end_cut m1 hoff1_ne0 (by rcases hstage1 with h | h <;> simp [h])]
          rw [fold_step_cons msg x ls _ _ hstep0, fold_stopped msg ls _ rfl]
          refine ⟨core.num.Usize.saturating_add pos tq, { m1 with stage := .Done }, [], .Shape .Cut, by simp, ?_, (fun _ h => by cases h), by simp⟩
          rw [opt_present_eq]; simp [hopt1, hsec1]
      | ok rq =>
        obtain ⟨q, e1, tbl1⟩ := rq
        rintro ⟨he1, he1_le, hrep1, hprior1, hopt1, hhv1, qev, hqk, hqc, hqs, hqe, hcomp⟩
        have hpos1_val : (core.num.Usize.saturating_add pos tq).val = e1 := by
          simp [core.num.Usize.saturating_add_val_eq, UScalar.max_USize_eq]; omega
        have hpos1_eq : core.num.Usize.saturating_add pos tq = DnsRData.mkUsize e1 :=
          UScalar.eq_of_val_eq (by rw [hpos1_val, DnsRData.mkUsize_val _ (by omega)])
        have he1_ge : pos.val + 5 ≤ e1 := by
          unfold Dns.decodeQuestion at hdq; simp only [List.length_map] at hdq
          cases hdn : Dns.decodeName wire(msg.val) tbl msg.val.length pos.val with
          | error _ => rw [hdn] at hdq; simp [Bind.bind, Except.bind] at hdq
          | ok rdn =>
            obtain ⟨nN, eN, tblN⟩ := rdn
            rw [hdn] at hdq
            simp only [Bind.bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hdq
            by_cases h4 : eN + 4 > msg.val.length
            · rw [ite_eq_left h4] at hdq; cases hdq
            · rw [ite_eq_right h4] at hdq; simp only [Except.ok.injEq, Prod.mk.injEq] at hdq
              obtain ⟨-, heq_e1, -⟩ := hdq
              obtain ⟨hlt_dn, -, -⟩ := DnsRData.decodeName_bounds wire(msg.val) tbl msg.val.length pos.val h12 hprior nN eN tblN hdn
              omega
        have hfuel_ls : msg.val.length - e1 + 1 ≤ ls.length := by
          simp only [List.length_cons] at hfuel; omega
        obtain ⟨hnext, hdone_iff, hdone_props, hcont_props⟩ :=
          completed_to_next msg m m1 (.Question qev) tbl1 (DnsRData.mkUsize e1) (k + 1) c1 c2 c3 false
            hk hc1 hc2 hc3 hcs (by rw [DnsRData.mkUsize_val _ (by omega)]; omega)
            (by rw [DnsRData.mkUsize_val _ (by omega)]; exact he1_le) hmax hrep1
            (by rw [DnsRData.mkUsize_val _ (by omega)]; exact hprior1)
            (by simpa [hopt] using hcomp) (by omega) (by rw [hsec0]; exact hcnt0)
        simp only [hsec0, ↓reduceIte, Nat.add_sub_cancel, show (0 : Nat) ≠ 1 by decide,
          show (0 : Nat) ≠ 2 by decide, show (0 : Nat) ≠ 3 by decide] at hdone_iff hcont_props
        have hhead1 : ∀ (qev' : dns_message.Question) (rest tail : List dns_message.Event),
            dns_message.Event.Question qev :: tail = .Question qev' :: rest →
              qev'.name.wire.start.val = pos.val := by
          intro qev' rest tail h2
          simp only [List.cons.injEq, dns_message.Event.Question.injEq] at h2
          rw [← h2.1, hqs]
        have hqmatch1 : QuestionsMatch msg [.Question qev] [q] := by
          refine ⟨hqk, hqc, ?_, ?_, ⟨tbl, tbl1, ?_⟩, trivial⟩
          · rw [hqs]; omega
          · omega
          · rw [hqs, hqe]; exact hdq
        simp only [Bind.bind, Except.bind]
        cases hdqs : Dns.decodeQuestions wire(msg.val) k tbl1 e1 with
        | error errRest =>
          intro _
          have hk_pos : k > 0 := by
            cases k with
            | zero => simp [Dns.decodeQuestions, pure, Except.pure] at hdqs
            | succ _ => omega
          have hndone : m1.stage ≠ .Done := fun h => hdone_iff.mp h (Or.inl ⟨le_refl _, by omega⟩)
          have hstep0 : parseStep msg (pos, m, evs, none, false) x =
              ok (DnsRData.mkUsize e1, { m1 with out := none }, evs ++ [.Question qev], none, false) := by
            simp [parseStep, hrun, bind_tc_ok, hpos1_eq, hnext, hndone]
          obtain ⟨hready1, -, hzeros⟩ := hcont_props hndone
          have hsec_next0 : ({ m1 with out := none } : RM).section.val = 0 := by
            by_contra hne0
            have hpos_s : 0 < ({ m1 with out := none } : RM).section.val := Nat.pos_of_ne_zero hne0
            have h0 := hzeros 0 (le_refl _) hpos_s
            simp at h0; omega
          rw [hsec_next0] at hready1
          have hih := ih ls (DnsRData.mkUsize e1) { m1 with out := none } tbl1 (evs ++ [.Question qev])
            c1 c2 c3 (by omega) hc1 hc2 hc3 (by rw [DnsRData.mkUsize_val _ (by omega)]; exact hfuel_ls)
            (fun _ => hready1)
          rw [DnsRData.mkUsize_val _ (by omega), hdqs] at hih
          obtain ⟨posF, pF, evsF, errF, hfoldF, hoptF, hevsF, hlenF⟩ := hih hk_pos
          refine ⟨posF, pF, .Question qev :: evsF, errF, ?_, hoptF, ?_, by simp; omega⟩
          · rw [fold_step_cons msg x ls _ _ hstep0, hfoldF, List.append_assoc]; rfl
          · intro e he; rcases List.mem_cons.mp he with rfl | he'
            · trivial
            · exact hevsF e he'
        | ok rqs =>
          obtain ⟨qs, eF, tblF⟩ := rqs
          simp only [pure, Except.pure]
          refine ⟨fun h => by omega, fun _ => ?_⟩
          cases k with
          | zero =>
            simp only [Dns.decodeQuestions, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hdqs
            obtain ⟨rfl, rfl, rfl⟩ := hdqs
            refine ⟨by omega, he1_le, ?_⟩
            by_cases hall0 : c1 = 0 ∧ c2 = 0 ∧ c3 = 0
            · have hdone : m1.stage = .Done := hdone_iff.mpr (by omega)
              have hstep0 : parseStep msg (pos, m, evs, none, false) x =
                  ok (DnsRData.mkUsize e1, { m1 with out := none }, evs ++ [.Question qev], none, true) := by
                simp [parseStep, hrun, bind_tc_ok, hpos1_eq, hnext, hdone]
              refine ⟨ls, [.Question qev], DnsRData.mkUsize e1, { m1 with out := none },
                rfl, hqmatch1, fun qev' rest h => hhead1 qev' rest [] h,
                DnsRData.mkUsize_val _ (by omega), Or.inl ?_⟩
              refine ⟨hall0.1, hall0.2.1, hall0.2.2, ?_, (hdone_props hdone).2.2.2⟩
              rw [fold_step_cons msg x ls _ _ hstep0, fold_stopped msg ls _ rfl]
            · have hposC : c1 > 0 ∨ c2 > 0 ∨ c3 > 0 := by omega
              have hndone : m1.stage ≠ .Done := fun h => hdone_iff.mp h (by omega)
              have hstep0 : parseStep msg (pos, m, evs, none, false) x =
                  ok (DnsRData.mkUsize e1, { m1 with out := none }, evs ++ [.Question qev], none, false) := by
                simp [parseStep, hrun, bind_tc_ok, hpos1_eq, hnext, hndone]
              obtain ⟨hready1, -, hzeros⟩ := hcont_props hndone
              have hsec_pos : 1 ≤ m1.section.val := by
                by_contra h0
                have hs0' : m1.section.val = 0 := by omega
                have hst1 := hready1.next_stage
                rw [hs0'] at hst1; simp [hready1.counts_eq, mkU16_val 0 (by decide)] at hst1
              have hsec_le3 : m1.section.val ≤ 3 := by
                have hst1 := hready1.next_stage
                by_cases h4 : m1.section.val = 4
                · rw [h4] at hst1; simp at hst1; exact absurd hst1 hndone
                · simp [h4] at hst1; omega
              refine ⟨ls, [.Question qev], DnsRData.mkUsize e1, { m1 with out := none },
                rfl, hqmatch1, fun qev' rest h => hhead1 qev' rest [] h,
                DnsRData.mkUsize_val _ (by omega), Or.inr ⟨hposC, hfuel_ls,
                fold_step_cons msg x ls _ _ hstep0, m1.section.val, hsec_pos, hsec_le3, ?_, ?_, ?_, hready1⟩⟩
              · intro hc1p; by_contra hne1
                have hgt1 : 1 < ({ m1 with out := none } : RM).section.val := by simp; omega
                have := hzeros 1 (by omega) hgt1; simp at this; omega
              · intro hc10 hc2p
                have hne1 : m1.section.val ≠ 1 := by
                  intro h1; have hst1 := hready1.next_stage
                  rw [h1] at hst1; simp [hready1.counts_eq, hc10, mkU16_val 0 (by decide)] at hst1
                by_contra hne2
                have hgt2 : 2 < ({ m1 with out := none } : RM).section.val := by simp; omega
                have := hzeros 2 (by omega) hgt2; simp at this; omega
              · intro hc10 hc20 hc3p
                have hne1 : m1.section.val ≠ 1 := by
                  intro h1; have hst1 := hready1.next_stage
                  rw [h1] at hst1; simp [hready1.counts_eq, hc10, mkU16_val 0 (by decide)] at hst1
                have hne2 : m1.section.val ≠ 2 := by
                  intro h2; have hst1 := hready1.next_stage
                  rw [h2] at hst1; simp [hready1.counts_eq, hc20, mkU16_val 0 (by decide)] at hst1
                omega
          | succ k' =>
            have hndone : m1.stage ≠ .Done := fun h => hdone_iff.mp h (Or.inl ⟨le_refl _, by omega⟩)
            have hstep0 : parseStep msg (pos, m, evs, none, false) x =
                ok (DnsRData.mkUsize e1, { m1 with out := none }, evs ++ [.Question qev], none, false) := by
              simp [parseStep, hrun, bind_tc_ok, hpos1_eq, hnext, hndone]
            obtain ⟨hready1, -, hzeros⟩ := hcont_props hndone
            have hsec_next0 : ({ m1 with out := none } : RM).section.val = 0 := by
              by_contra hne0
              have hpos_s : 0 < ({ m1 with out := none } : RM).section.val := Nat.pos_of_ne_zero hne0
              have := hzeros 0 (le_refl _) hpos_s; simp at this
            rw [hsec_next0] at hready1
            have hih := ih ls (DnsRData.mkUsize e1) { m1 with out := none } tbl1 (evs ++ [.Question qev])
              c1 c2 c3 (by omega) hc1 hc2 hc3 (by rw [DnsRData.mkUsize_val _ (by omega)]; exact hfuel_ls)
              (fun _ => hready1)
            rw [DnsRData.mkUsize_val _ (by omega), hdqs] at hih
            obtain ⟨heF_ge, heF_le, lRem, evsQ', posE, mE, hlenQ', hqm', -, hposE, hcases⟩ := hih.2 (by omega)
            refine ⟨by omega, heF_le, lRem, .Question qev :: evsQ', posE, mE, by simp [hlenQ'],
              questionsMatch_append msg [.Question qev] [q] evsQ' qs hqmatch1 hqm',
              fun qev' rest h => hhead1 qev' rest evsQ' h, hposE, ?_⟩
            rcases hcases with ⟨hc10, hc20, hc30, hfoldE, hoptE⟩ | ⟨hposC, hfl, hfoldE, secN, hs1, hs3, h1, h2, h3, hrN⟩
            · left; refine ⟨hc10, hc20, hc30, ?_, hoptE⟩
              rw [fold_step_cons msg x ls _ _ hstep0, hfoldE, List.append_assoc]; rfl
            · right; refine ⟨hposC, hfl, ?_, secN, hs1, hs3, h1, h2, h3, hrN⟩
              rw [fold_step_cons msg x ls _ _ hstep0, hfoldE, List.append_assoc]; rfl

/-! ## Section-scanning helpers (`plainRRs`, `optCount`, `scanSection`, `recoverAdditionalOpt`) -/

theorem plainRRs_ok_iff : ∀ (rs : List Dns.AdditionalRecord),
    (∃ ps, Dns.plainRRs rs = .ok ps) ↔ Dns.optCount rs = 0 := by
  intro rs; induction rs with
  | nil => simp [Dns.plainRRs, Dns.optCount, pure, Except.pure]
  | cons r rest ih =>
    cases r with
    | opt o =>
      simp [Dns.plainRRs, Dns.optCount, throw, throwThe, MonadExceptOf.throw]
    | rr rr =>
      have hopt_cons : Dns.optCount (.rr rr :: rest) = Dns.optCount rest := by
        simp [Dns.optCount]
      rw [hopt_cons, ← ih]
      simp only [Dns.plainRRs, Bind.bind, Except.bind, pure, Except.pure]
      cases Dns.plainRRs rest <;> simp

theorem plainRRs_map_rr : ∀ (rs : List Dns.AdditionalRecord) (ps : List Dns.RR),
    Dns.plainRRs rs = .ok ps → rs = ps.map .rr := by
  intro rs; induction rs with
  | nil => intro ps h; simp [Dns.plainRRs, pure, Except.pure] at h; subst h; rfl
  | cons r rest ih =>
    intro ps h
    cases r with
    | opt _ => simp [Dns.plainRRs, throw, throwThe, MonadExceptOf.throw] at h
    | rr rr =>
      simp only [Dns.plainRRs, Bind.bind, Except.bind, pure, Except.pure] at h
      cases h' : Dns.plainRRs rest with
      | error _ => rw [h'] at h; cases h
      | ok ps' =>
        rw [h'] at h; simp only [Except.ok.injEq] at h; subst h
        simp [ih ps' h']

theorem scanSection_of_ok (M : Dns.Bytes) (opq inAdd : Bool) :
    ∀ (k : Nat) (tbl : Dns.Table) (pos : Nat) (rs : List Dns.AdditionalRecord) (e : Nat) (tbl' : Dns.Table),
      Dns.decodeRecords M opq k tbl pos = .ok (rs, e, tbl') →
      (Dns.scanSection M opq inAdd k tbl pos).1 = Dns.optCount rs ∧
      (Dns.scanSection M opq inAdd k tbl pos).2.2 = some (e, tbl') := by
  intro k; induction k with
  | zero =>
    intro tbl pos rs e tbl' h
    simp only [Dns.decodeRecords, Dns.scanSection, Dns.optCount, pure, Except.pure,
      Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩
  | succ k ih =>
    intro tbl pos rs e tbl' h
    simp only [Dns.decodeRecords, Bind.bind, Except.bind] at h
    cases h1 : Dns.decodeRecord M opq tbl pos with
    | error _ => rw [h1] at h; cases h
    | ok r1 =>
      obtain ⟨rec, p1, t1⟩ := r1
      rw [h1] at h; simp only at h
      cases h2 : Dns.decodeRecords M opq k t1 p1 with
      | error _ => rw [h2] at h; cases h
      | ok r2 =>
        obtain ⟨rs2, e2, t2⟩ := r2
        rw [h2] at h; simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        have ⟨hc, hrest⟩ := ih t1 p1 rs2 e2 t2 h2
        unfold Dns.scanSection
        rw [h1]
        cases rec <;> simp [Dns.optCount, hc, hrest]

theorem scanSection_of_error (M : Dns.Bytes) (opq inAdd : Bool) :
    ∀ (k : Nat) (tbl : Dns.Table) (pos : Nat) (err : Dns.DecodeError),
      Dns.decodeRecords M opq k tbl pos = .error err →
      (Dns.scanSection M opq inAdd k tbl pos).2.2 = none := by
  intro k; induction k with
  | zero => intro tbl pos err h; simp [Dns.decodeRecords, pure, Except.pure] at h
  | succ k ih =>
    intro tbl pos err h
    simp only [Dns.decodeRecords, Bind.bind, Except.bind] at h
    cases h1 : Dns.decodeRecord M opq tbl pos with
    | error e1 => unfold Dns.scanSection; rw [h1]
    | ok r1 =>
      obtain ⟨rec, p1, t1⟩ := r1
      rw [h1] at h; simp only at h
      cases h2 : Dns.decodeRecords M opq k t1 p1 with
      | ok _ => rw [h2] at h; simp [pure, Except.pure] at h
      | error e2 =>
        have hnone := ih t1 p1 e2 h2
        unfold Dns.scanSection; rw [h1]
        cases rec <;> simp [hnone]

theorem recoverAdditionalOpt_none_of_scan0 (M : Dns.Bytes) (opq inAdd : Bool) :
    ∀ (k : Nat) (tbl : Dns.Table) (pos : Nat),
      (Dns.scanSection M opq inAdd k tbl pos).1 = 0 →
      Dns.recoverAdditionalOpt M opq k tbl pos = none := by
  intro k; induction k with
  | zero => intro _ _ _; rfl
  | succ k ih =>
    intro tbl pos h
    unfold Dns.scanSection at h
    unfold Dns.recoverAdditionalOpt
    cases h1 : Dns.decodeRecord M opq tbl pos with
    | error _ => rfl
    | ok r1 =>
      obtain ⟨rec, p1, t1⟩ := r1
      rw [h1] at h; dsimp only at h
      cases rec with
      | opt _ => simp at h
      | rr _ => exact ih t1 p1 h

theorem recordsMatch_all_rec (msg : Slice U8) (sec : dns_message.Section) :
    ∀ evsR rs, RecordsMatch msg sec evsR rs →
      ∀ e ∈ evsR, match e with | .Record _ _ => True | _ => False := by
  intro evsR; induction evsR with
  | nil => intro _ _ _ h; cases h
  | cons e es ih =>
    intro rs hm e' he'
    cases e with
    | Header _ | Question _ => cases rs <;> simp [RecordsMatch] at hm
    | Record s rec =>
      cases rs with
      | nil => simp [RecordsMatch] at hm
      | cons r' rs' =>
        rcases List.mem_cons.mp he' with rfl | hmem
        · trivial
        · cases r' <;> simp [RecordsMatch] at hm
          · exact ih _ hm.2.2.2.2.2 e' hmem
          · exact ih _ hm.2.2.2.2.2.2.2.2.2 e' hmem

theorem recordsMatch_length (msg : Slice U8) (sec : dns_message.Section) :
    ∀ evsR rs, RecordsMatch msg sec evsR rs → evsR.length = rs.length := by
  intro evsR; induction evsR with
  | nil => intro rs hm; cases rs <;> simp [RecordsMatch] at hm ⊢
  | cons e es ih =>
    intro rs hm
    cases e with
    | Header _ | Question _ => cases rs <;> simp [RecordsMatch] at hm
    | Record s rec =>
      cases rs with
      | nil => simp [RecordsMatch] at hm
      | cons r' rs' =>
        cases r' <;> simp [RecordsMatch] at hm
        · exact congrArg Nat.succ (ih _ hm.2.2.2.2.2)
        · exact congrArg Nat.succ (ih _ hm.2.2.2.2.2.2.2.2.2)

theorem questionsMatch_length (msg : Slice U8) :
    ∀ evsQ qs, QuestionsMatch msg evsQ qs → evsQ.length = qs.length := by
  intro evsQ; induction evsQ with
  | nil => intro qs hm; cases qs <;> simp [QuestionsMatch] at hm ⊢
  | cons e es ih =>
    intro qs hm
    cases e <;> cases qs <;> simp [QuestionsMatch] at hm
    exact congrArg Nat.succ (ih _ hm.2.2.2.2.2)

/-- Predicate that a single `dns_message.Record` event carries the fields of `o : Dns.Opt`. -/
def OptRecMatches (msg : Slice U8) (rec : dns_message.Record) (o : Dns.Opt) : Prop :=
  rec.kind = 41#u16 ∧
  rec.class.val = o.udpPayloadSize.val ∧
  rec.ttl.val / 2 ^ 24 % 256 = o.extendedRcode.val ∧
  rec.ttl.val / 2 ^ 16 % 256 = o.version.val ∧
  (rec.ttl.val / 2 ^ 15 % 2 == 1) = o.dnssecOk ∧
  rec.ttl.val % 2 ^ 15 = o.z.val ∧
  Dns.decodeOptions wire(msg.val) rec.data.end.val rec.data.start.val = .ok o.options

/-- Whether an event is anything but an OPT record (TYPE 41) of the additional section. -/
def NotAdditionalOpt : dns_message.Event → Prop
  | .Record .Additional r => r.kind ≠ 41#u16
  | _ => True

theorem notAdditionalOpt_of_kind (s : dns_message.Section) (rec : dns_message.Record)
    (h : rec.kind ≠ 41#u16) : NotAdditionalOpt (.Record s rec) := by
  cases s <;> simp [NotAdditionalOpt, h]

/-- The first OPT record of the additional section among the events `evs`
carries the fields of `o`. -/
def FirstOptRec (msg : Slice U8) (evs : List dns_message.Event) (o : Dns.Opt) : Prop :=
  ∃ pre rec post, evs = pre ++ .Record .Additional rec :: post ∧
    (∀ e ∈ pre, NotAdditionalOpt e) ∧ OptRecMatches msg rec o

theorem firstOptRec_head (msg : Slice U8) (rec : dns_message.Record) (evs : List dns_message.Event)
    (o : Dns.Opt) (h : OptRecMatches msg rec o) : FirstOptRec msg (.Record .Additional rec :: evs) o :=
  ⟨[], rec, evs, rfl, (fun _ h => by cases h), h⟩

theorem firstOptRec_append (msg : Slice U8) (pre evs : List dns_message.Event) (o : Dns.Opt)
    (hpre : ∀ e ∈ pre, NotAdditionalOpt e) (h : FirstOptRec msg evs o) :
    FirstOptRec msg (pre ++ evs) o := by
  obtain ⟨pre', rec, post, rfl, hpre', hm⟩ := h
  refine ⟨pre ++ pre', rec, post, by simp, fun e he => ?_, hm⟩
  rcases List.mem_append.mp he with h | h
  · exact hpre e h
  · exact hpre' e h

theorem firstOptRec_cons (msg : Slice U8) (e : dns_message.Event) (evs : List dns_message.Event)
    (o : Dns.Opt) (he : NotAdditionalOpt e) (h : FirstOptRec msg evs o) :
    FirstOptRec msg (e :: evs) o :=
  firstOptRec_append msg [e] evs o (fun x hx => by rw [List.mem_singleton.mp hx]; exact he) h

theorem firstOptRec_mem (msg : Slice U8) (evs : List dns_message.Event) (o : Dns.Opt)
    (h : FirstOptRec msg evs o) : ∃ rec, .Record .Additional rec ∈ evs ∧ OptRecMatches msg rec o := by
  obtain ⟨pre, rec, post, rfl, -, hm⟩ := h
  exact ⟨rec, by simp, hm⟩

/-- Question events are no OPT record. -/
theorem questionsMatch_notAdditionalOpt (msg : Slice U8) :
    ∀ evsQ qs, QuestionsMatch msg evsQ qs → ∀ e ∈ evsQ, NotAdditionalOpt e := by
  intro evsQ; induction evsQ with
  | nil => intro _ _ _ h; cases h
  | cons e es ih =>
    intro qs hm e' he'
    cases e with
    | Header _ | Record _ _ => cases qs <;> simp [QuestionsMatch] at hm
    | Question qev =>
      cases qs with
      | nil => simp [QuestionsMatch] at hm
      | cons q qs' =>
        simp only [QuestionsMatch] at hm
        rcases List.mem_cons.mp he' with rfl | hmem
        · trivial
        · exact ih _ hm.2.2.2.2.2 e' hmem

/-- The events of records of the answer or authority section hold no OPT
record of the additional section. -/
theorem recordsMatch_notAdditionalOpt (msg : Slice U8) (sec : dns_message.Section)
    (hsec : sec ≠ .Additional) :
    ∀ evsR rs, RecordsMatch msg sec evsR rs → ∀ e ∈ evsR, NotAdditionalOpt e := by
  intro evsR; induction evsR with
  | nil => intro _ _ _ h; cases h
  | cons e es ih =>
    intro rs hm e' he'
    cases e with
    | Header _ | Question _ => cases rs <;> simp [RecordsMatch] at hm
    | Record s rec =>
      cases rs with
      | nil => simp [RecordsMatch] at hm
      | cons r' rs' =>
        cases r' with
        | rr r =>
          simp only [RecordsMatch] at hm
          rcases List.mem_cons.mp he' with rfl | hmem
          · cases s <;> simp [NotAdditionalOpt, hm.2.1]
          · exact ih _ hm.2.2.2.2.2 e' hmem
        | opt o =>
          simp only [RecordsMatch] at hm
          exact absurd hm.2.1 hsec

/-- Record-section loop for sections `sec ∈ {1, 2, 3}` (Answer, Authority, Additional). -/
theorem records_loop (msg : Slice U8) (hmax : msg.val.length + 65600 ≤ Usize.max) (sec : Nat)
    (hs1 : 1 ≤ sec) (hs3 : sec ≤ 3) :
    ∀ (k : Nat) (l : List Nat) (pos : Usize) (m : RM) (tbl : Dns.Table)
      (evs : List dns_message.Event) (c1 c2 c3 : Nat) (optSeen : Bool),
      k < 2 ^ 16 → c1 < 2 ^ 16 → c2 < 2 ^ 16 → c3 < 2 ^ 16 →
      (if sec = 1 then c1 else if sec = 2 then c2 else c3) = k →
      (sec > 1 → c1 = 0) → (sec > 2 → c2 = 0) →
      (sec < 3 → optSeen = false) →
      msg.val.length - pos.val + 1 ≤ l.length →
      (k > 0 → Ready msg m tbl pos sec 0 c1 c2 c3 optSeen) →
      let sc := Dns.scanSection wire(msg.val) true (sec == 3) k tbl pos.val
      (k > 0 →
        match Dns.decodeRecords wire(msg.val) true k tbl pos.val with
        | .ok (rs, e, tbl') =>
          if (sec < 3 ∧ Dns.optCount rs > 0) ∨
             (sec = 3 ∧ (if optSeen then 1 else 0) + Dns.optCount rs > 1) then
            ∃ posF pF evsR errF,
              List.foldlM (parseStep msg) (pos, m, evs, none, false) l =
                ok (posF, pF, evs ++ evsR, some errF, true) ∧
              dns_message.ReadMessage.opt_present pF = ok true ∧
              (∀ e ∈ evsR, match e with | .Record _ _ => True | _ => False)
          else
            e ≤ msg.val.length ∧
            let optSeen' := optSeen || decide (Dns.optCount rs > 0)
            ∃ lRem evsR posE mE,
              RecordsMatch msg (DnsRData.secOf sec) evsR rs ∧
              posE.val = e ∧
              (sec = 3 → optSeen = false → ∀ o,
                Dns.recoverAdditionalOpt wire(msg.val) true k tbl pos.val = some o →
                FirstOptRec msg evsR o) ∧
              (((sec = 1 ∧ c2 = 0 ∧ c3 = 0) ∨ (sec = 2 ∧ c3 = 0) ∨ sec = 3) ∧
                List.foldlM (parseStep msg) (pos, m, evs, none, false) l =
                  ok (posE, mE, evs ++ evsR, none, true) ∧
                dns_message.ReadMessage.opt_present mE = ok optSeen' ∨
               (((sec = 1 ∧ (c2 > 0 ∨ c3 > 0)) ∨ (sec = 2 ∧ c3 > 0)) ∧
                msg.val.length - e + 1 ≤ lRem.length ∧
                List.foldlM (parseStep msg) (pos, m, evs, none, false) l =
                  List.foldlM (parseStep msg) (posE, mE, evs ++ evsR, none, false) lRem ∧
                ∃ secNext, sec < secNext ∧ secNext ≤ 3 ∧
                  (sec = 1 → c2 > 0 → secNext = 2) ∧
                  (sec = 1 → c2 = 0 → c3 > 0 → secNext = 3) ∧
                  (sec = 2 → c3 > 0 → secNext = 3) ∧
                  Ready msg mE tbl' posE secNext 0 0 (if sec = 1 then c2 else 0) c3 optSeen'))
        | .error _ =>
          ∃ posF pF evsR errF,
            List.foldlM (parseStep msg) (pos, m, evs, none, false) l =
              ok (posF, pF, evs ++ evsR, some errF, true) ∧
            dns_message.ReadMessage.opt_present pF = ok (optSeen || decide (sc.1 > 0)) ∧
            (sec = 3 → optSeen = false → sc.1 = 1 → ∀ o,
              Dns.recoverAdditionalOpt wire(msg.val) true k tbl pos.val = some o →
              FirstOptRec msg evsR o) ∧
            (∀ e ∈ evsR, match e with | .Record _ _ => True | _ => False)) := by
  intro k; induction k with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hk; omega
  | succ k ih =>
    intro l pos m tbl evs c1 c2 c3 optSeen hk hc1 hc2 hc3 hsec_k hc10 hc20 hopt_lt hfuel hready_pos sc _
    have hready := hready_pos (by omega)
    obtain ⟨hoff, h12, hle, hrep, hprior, hcs, -, -, -, -, hopt, hhv, ho, hsec_eq, hstage⟩ := hready
    simp only [show sec ≠ 4 by omega, ↓reduceIte] at hstage
    obtain ⟨-, hstN, hcnt_nz, hscan⟩ := hstage
    have hcntU : m.counts.val[m.section.val]! ≠ 0#u16 := fun h => by
      rw [hsec_eq] at h; exact hcnt_nz (by rw [h]; rfl)
    cases l with
    | nil => simp at hfuel
    | cons x ls =>
      obtain ⟨tr, m1, hrun, hstep⟩ := record_step msg m tbl hrep (by rw [hoff]; exact hprior)
        (by rw [hoff]; exact h12) (by rw [hoff]; exact hle) hmax hstN
        (by rw [hsec_eq]; exact hs1) (by rw [hsec_eq]; exact hs3) hcntU
        (by rw [hoff]; exact hscan) hhv ho
      rw [hoff] at hrun hstep
      simp only [Dns.decodeRecords, Dns.scanSection, Dns.recoverAdditionalOpt, Bind.bind, Except.bind]
      revert hstep
      cases hdr : Dns.decodeRecord wire(msg.val) true tbl pos.val with
      | error errR =>
        rintro ⟨hfail, hoptP⟩
        dsimp only [sc]
        simp only [Dns.scanSection, hdr]
        have hoptP_eq :
            (m1.opt_seen ||
              (m1.section != 0#usize && decide (2 ≤ m1.have.val) &&
                decide (m1.fixed.val[0]! = 0#u8) && decide (m1.fixed.val[1]! = 41#u8))) =
            (optSeen || decide ((if errR.isOptProblem ||
              match Dns.decodeName wire(msg.val) tbl (List.map (fun b : U8 => UInt8.ofBitVec b.bv) msg.val).length pos.val with
              | .ok (_, e, _) => decide (e + 2 ≤ (List.map (fun b : U8 => UInt8.ofBitVec b.bv) msg.val).length) &&
                  (Dns.be16 wire(msg.val) e == Dns.RRType.opt)
              | .error _ => false then (1 : Nat) else 0) > 0)) := by
          have h1 := hoptP
          rw [opt_present_eq] at h1
          simp only [ok.injEq] at h1
          rw [h1, hopt, List.length_map]
          cases optSeen <;> cases errR.isOptProblem
          · cases Dns.decodeName wire(msg.val) tbl msg.val.length pos.val with
            | error _ => rfl
            | ok v =>
              by_cases ha : v.2.1 + 2 ≤ msg.val.length <;>
                by_cases hb : Dns.be16 wire(msg.val) v.2.1 = 41 <;>
                simp [ha, hb, Dns.RRType.opt]
          · simp
          · simp
          · simp
        rcases hfail with ⟨err', hout1, hst1⟩ | ⟨hout1, hst1, hoff1_ne0, hpos1⟩
        · have hstep0 : parseStep msg (pos, m, evs, none, false) x =
              ok (core.num.Usize.saturating_add pos tr, { m1 with out := none }, evs, some err', true) := by
            simp [parseStep, hrun, bind_tc_ok, next_some m1 (.Err err') hout1]
          rw [fold_step_cons msg x ls _ _ hstep0, fold_stopped msg ls _ rfl]
          refine ⟨core.num.Usize.saturating_add pos tr, { m1 with out := none }, [], err', by simp, ?_, (fun _ _ _ _ h => by cases h), (fun _ h => by cases h)⟩
          rw [opt_present_eq]; exact congrArg ok hoptP_eq
        · have hstep0 : parseStep msg (pos, m, evs, none, false) x =
              ok (core.num.Usize.saturating_add pos tr, { m1 with stage := .Done }, evs, some (.Shape .Cut), true) := by
            simp [parseStep, hrun, bind_tc_ok, next_none m1 hout1,
              end_cut m1 hoff1_ne0 (by rcases hst1 with h | h | h <;> simp [h])]
          rw [fold_step_cons msg x ls _ _ hstep0, fold_stopped msg ls _ rfl]
          refine ⟨core.num.Usize.saturating_add pos tr, { m1 with stage := .Done }, [], .Shape .Cut, by simp, ?_, (fun _ _ _ _ h => by cases h), (fun _ h => by cases h)⟩
          rw [opt_present_eq]; exact congrArg ok hoptP_eq
      | ok rrec =>
        obtain ⟨rec1, e1, tbl1⟩ := rrec
        cases rec1 with
        | opt o =>
          rintro ⟨hout_add, hmult, hok_opt⟩
          dsimp only [sc]
          simp only [Dns.scanSection, hdr]
          have hbad_cond : ∀ (rs2 : List Dns.AdditionalRecord),
              (sec < 3 ∨ optSeen = true) →
              (sec < 3 ∧ Dns.optCount (.opt o :: rs2) > 0) ∨
              (sec = 3 ∧ (if optSeen then 1 else 0) + Dns.optCount (.opt o :: rs2) > 1) := by
            intro rs2 hbad
            simp only [Dns.optCount, List.filter_cons, ↓reduceIte, List.length_cons]
            rcases hbad with hlt | ht
            · left; exact ⟨hlt, by omega⟩
            · by_cases hs3e : sec = 3
              · right; exact ⟨hs3e, by simp [ht]⟩
              · left; exact ⟨by omega, by omega⟩
          -- Check if `sec ≠ 3` or `optSeen = true`: immediate OPT fault, `opt_present = ok true`!
          by_cases hbad : sec < 3 ∨ optSeen = true
          · obtain ⟨err', hout1, hst1, hopt1⟩ :
                ∃ err', m1.out = some (.Err err') ∧ m1.stage = .Done ∧
                  dns_message.ReadMessage.opt_present m1 = ok true := by
              rcases hbad with hlt | ht
              · exact hout_add (by rw [hsec_eq]; omega)
              · by_cases hs3e : sec = 3
                · exact hmult (by rw [hsec_eq, hs3e]) (by rw [hopt, ht])
                · exact hout_add (by rw [hsec_eq]; omega)
            have hstep0 : parseStep msg (pos, m, evs, none, false) x =
                ok (core.num.Usize.saturating_add pos tr, { m1 with out := none }, evs, some err', true) := by
              simp [parseStep, hrun, bind_tc_ok, next_some m1 (.Err err') hout1]
            have hoptT : dns_message.ReadMessage.opt_present { m1 with out := none } = ok true := by
              rw [opt_present_eq]; rw [opt_present_eq] at hopt1; exact hopt1
            cases hdrest : Dns.decodeRecords wire(msg.val) true k tbl1 e1 with
            | error _ =>
              dsimp only
              rw [fold_step_cons msg x ls _ _ hstep0, fold_stopped msg ls _ rfl]
              refine ⟨core.num.Usize.saturating_add pos tr, { m1 with out := none }, [], err', by simp, by rw [hoptT]; simp,
                (fun hs3' hf' => False.elim (hbad.elim (fun h => by omega) (fun h => absurd (hf'.symm.trans h) (by decide)))),
                (fun _ h => by cases h)⟩
            | ok rrest =>
              obtain ⟨rs2, e2, tbl2⟩ := rrest
              dsimp only
              simp only [pure, Except.pure, ite_eq_left (hbad_cond rs2 hbad)]
              rw [fold_step_cons msg x ls _ _ hstep0, fold_stopped msg ls _ rfl]
              exact ⟨core.num.Usize.saturating_add pos tr, { m1 with out := none }, [], err', by simp, hoptT, fun _ h => by cases h⟩
          · -- Valid first OPT in Additional (`sec = 3, optSeen = false`)!
            have hs3e : sec = 3 := by omega
            have hoptF : optSeen = false := by
              cases ho_b : optSeen
              · rfl
              · exact absurd (Or.inr ho_b) hbad
            obtain ⟨he1, he1_le, hrep1, hprior1, hopt1, hhv1, rec, hk41, hcls_o, hrc_o, hv_o, hdo_o, hz_o, hopt_o, hcomp⟩ :=
              hok_opt (by rw [hsec_eq, hs3e]) (by rw [hopt, hoptF])
            have hpos1_val : (core.num.Usize.saturating_add pos tr).val = e1 := by
              rw [core.num.Usize.saturating_add_val_eq, UScalar.max_USize_eq, he1]; exact Nat.min_eq_right (by omega)
            have hpos1_eq : core.num.Usize.saturating_add pos tr = DnsRData.mkUsize e1 :=
              UScalar.eq_of_val_eq (by rw [hpos1_val, DnsRData.mkUsize_val _ (by omega)])
            have he1_ge : pos.val + 11 ≤ e1 := by
              unfold Dns.decodeRecord at hdr; simp only [List.length_map] at hdr
              cases hdn : Dns.decodeName wire(msg.val) tbl msg.val.length pos.val with
              | error _ => rw [hdn] at hdr; simp [Bind.bind, Except.bind] at hdr
              | ok rdn =>
                obtain ⟨nN, eN, tblN⟩ := rdn
                rw [hdn] at hdr; simp only [Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hdr
                by_cases h10 : eN + 10 > msg.val.length
                · rw [ite_eq_left h10] at hdr; cases hdr
                rw [ite_eq_right h10] at hdr
                by_cases hrend : eN + 10 + Dns.be16 wire(msg.val) (eN + 8) > msg.val.length
                · rw [ite_eq_left hrend] at hdr; cases hdr
                rw [ite_eq_right hrend] at hdr
                by_cases hoptk : Dns.be16 wire(msg.val) eN = Dns.RRType.opt
                · rw [ite_eq_left (by simp [hoptk])] at hdr
                  by_cases hrt : Dns.octet wire(msg.val) pos.val = 0
                  · rw [ite_eq_right (by simp [hrt])] at hdr
                    cases hdo : Dns.decodeOptions wire(msg.val) (eN + 10 + Dns.be16 wire(msg.val) (eN + 8)) (eN + 10) with
                    | error _ => rw [hdo] at hdr; simp at hdr
                    | ok _ =>
                      rw [hdo] at hdr; simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hdr
                      obtain ⟨-, rfl, -⟩ := hdr
                      obtain ⟨hlt_dn, -, -⟩ := DnsRData.decodeName_bounds wire(msg.val) tbl msg.val.length pos.val h12 hprior nN eN tblN hdn
                      omega
                  · rw [ite_eq_left (by simp [hrt])] at hdr; cases hdr
                · rw [ite_eq_right (by simp [hoptk])] at hdr
                  cases hdrd : Dns.decodeRData wire(msg.val) true tblN _ _ _ with
                  | error _ => rw [hdrd] at hdr; simp at hdr
                  | ok _ => rw [hdrd] at hdr; simp [pure, Except.pure] at hdr
            have hc3_eq : c3 = k + 1 := by simp [hs3e] at hsec_k; exact hsec_k
            have hc1_0 : c1 = 0 := hc10 (by omega)
            have hc2_0 : c2 = 0 := hc20 (by omega)
            obtain ⟨hnext, hdone_iff, hdone_props, hcont_props⟩ :=
              completed_to_next msg m m1 (.Record .Additional rec) tbl1 (DnsRData.mkUsize e1) 0 c1 c2 c3 true
                (by decide) hc1 hc2 hc3 hcs (by rw [DnsRData.mkUsize_val _ (by omega)]; omega)
                (by rw [DnsRData.mkUsize_val _ (by omega)]; exact he1_le) hmax hrep1
                (by rw [DnsRData.mkUsize_val _ (by omega)]; exact hprior1)
                hcomp (by omega) (by rw [hsec_eq]; exact hcnt_nz)
            simp only [hsec_eq, hs3e, hc1_0, hc2_0, hc3_eq, ↓reduceIte, Nat.add_sub_cancel,
              show (3 : Nat) ≠ 0 by decide, show (3 : Nat) ≠ 1 by decide,
              show (3 : Nat) ≠ 2 by decide] at hdone_iff hcont_props
            have horm : OptRecMatches msg rec o := ⟨hk41, hcls_o, hrc_o, hv_o, hdo_o, hz_o, hopt_o⟩
            have hrm1 : RecordsMatch msg (DnsRData.secOf sec) [.Record .Additional rec] [.opt o] := by
              simp only [DnsRData.secOf, hs3e, show (3 : Nat) ≠ 1 by decide, show (3 : Nat) ≠ 2 by decide,
                ↓reduceIte, RecordsMatch, hk41, hcls_o, hrc_o, hv_o, hdo_o, hz_o, hopt_o, and_self]
            cases k with
            | zero =>
              simp only [Dns.decodeRecords, Dns.scanSection, pure, Except.pure, Dns.optCount,
                List.filter_cons, List.filter_nil, ↓reduceIte, List.length_cons, List.length_nil,
                hs3e, hoptF, show ¬ (3 < 3) by decide, false_and, false_or, show ¬ (0 + 1 > 1) by decide,
                Bool.false_or]
              have hdone : m1.stage = .Done := hdone_iff.mpr (by omega)
              have hstep0 : parseStep msg (pos, m, evs, none, false) x =
                  ok (DnsRData.mkUsize e1, { m1 with out := none }, evs ++ [.Record .Additional rec], none, true) := by
                simp [parseStep, hrun, bind_tc_ok, hpos1_eq, hnext, hdone]
              refine ⟨he1_le, ls, [.Record .Additional rec], DnsRData.mkUsize e1, { m1 with out := none },
                by rwa [← hs3e], DnsRData.mkUsize_val _ (by omega),
                (fun _ _ o' ho' => by cases ho'; exact firstOptRec_head msg rec _ _ horm),
                Or.inl ⟨Or.inr (Or.inr trivial), by rw [fold_step_cons msg x ls _ _ hstep0, fold_stopped msg ls _ rfl],
                  by simpa using (hdone_props hdone).2.2.2⟩⟩
            | succ k' =>
              have hndone : m1.stage ≠ .Done := by simp only [ne_eq, hdone_iff]; omega
              have hstep0 : parseStep msg (pos, m, evs, none, false) x =
                  ok (DnsRData.mkUsize e1, { m1 with out := none }, evs ++ [.Record .Additional rec], none, false) := by
                simp [parseStep, hrun, bind_tc_ok, hpos1_eq, hnext, hndone]
              obtain ⟨hready1, hge1, hzeros⟩ := hcont_props hndone
              have hsec_next3 : ({ m1 with out := none } : RM).section.val = 3 := by
                have hst1 := hready1.next_stage
                by_cases h4 : ({ m1 with out := none } : RM).section.val = 4
                · rw [h4] at hst1; simp at hst1; exact absurd hst1 hndone
                · simp only [h4, ↓reduceIte] at hst1
                  have hlt4' : m1.section.val < 4 := hst1.1
                  have hge3' : 3 ≤ m1.section.val := hge1
                  change m1.section.val = 3; omega
              rw [hsec_next3] at hready1
              have hfuel_ls : msg.val.length - e1 + 1 ≤ ls.length := by
                simp only [List.length_cons] at hfuel; omega
              have hih := ih ls (DnsRData.mkUsize e1) { m1 with out := none } tbl1
                (evs ++ [.Record .Additional rec]) 0 0 (k' + 1) true (by omega) (by decide) (by decide)
                (by omega) (by simp [hs3e]) (fun _ => rfl) (fun _ => rfl) (fun h => by omega)
                (by rw [DnsRData.mkUsize_val _ (by omega)]; exact hfuel_ls)
                (fun _ => by rw [hs3e]; simpa [Nat.add_sub_cancel] using hready1) (by omega)
              rw [DnsRData.mkUsize_val _ (by omega)] at hih
              cases hdrest : Dns.decodeRecords wire(msg.val) true (k' + 1) tbl1 e1 with
              | error errRest =>
                rw [hdrest] at hih
                obtain ⟨posF, pF, evsR, errF, hfoldF, hoptF', -, hallRec⟩ := hih
                refine ⟨posF, pF, .Record .Additional rec :: evsR, errF,
                  by rw [fold_step_cons msg x ls _ _ hstep0, hfoldF, List.append_assoc]; rfl,
                  by rw [hoptF]; simpa using hoptF',
                  (fun _ _ _ o' ho' => by cases ho'; exact firstOptRec_head msg rec _ _ horm),
                  (fun e he => Or.elim (List.mem_cons.mp he) (fun h => by rw [h]; trivial) (hallRec e))⟩
              | ok rrest =>
                obtain ⟨rs2, e2, tbl2⟩ := rrest
                rw [hdrest] at hih
                have hoc_cons : Dns.optCount (.opt o :: rs2) = Dns.optCount rs2 + 1 := by
                  simp [Dns.optCount]
                simp only [pure, Except.pure, hs3e, hoptF, hoc_cons, show ¬ (3 < 3) by decide,
                  false_and, false_or, true_and, Bool.false_eq_true, ↓reduceIte, ite_true, ite_false] at hih ⊢
                by_cases hopt2 : Dns.optCount rs2 > 0
                · rw [ite_eq_left (by omega : 1 + Dns.optCount rs2 > 1)] at hih
                  rw [ite_eq_left (by omega : 0 + (Dns.optCount rs2 + 1) > 1)]
                  obtain ⟨posF, pF, evsR, errF, hfoldF, hoptT, hallRec⟩ := hih
                  exact ⟨posF, pF, .Record .Additional rec :: evsR, errF,
                    by rw [fold_step_cons msg x ls _ _ hstep0, hfoldF, List.append_assoc]; rfl, hoptT,
                    fun e he => Or.elim (List.mem_cons.mp he) (fun h => by rw [h]; trivial) (hallRec e)⟩
                · rw [ite_eq_right (by omega : ¬ (1 + Dns.optCount rs2 > 1))] at hih
                  rw [ite_eq_right (by omega : ¬ (0 + (Dns.optCount rs2 + 1) > 1))]
                  obtain ⟨he2_le, lRem, evsR, posE, mE, hrm2, hposE, -, hcases⟩ := hih
                  rcases hcases with ⟨-, hfoldE, hoptE⟩ | ⟨himp, -⟩
                  · refine ⟨he2_le, lRem, .Record .Additional rec :: evsR, posE, mE,
                      by rw [← hs3e]; exact recordsMatch_append msg (DnsRData.secOf sec) [.Record .Additional rec] [.opt o] evsR rs2 hrm1 (by rwa [hs3e]),
                      hposE, (fun _ _ o' ho' => by cases ho'; exact firstOptRec_head msg rec _ _ horm),
                      Or.inl ⟨Or.inr (Or.inr trivial),
                        by rw [fold_step_cons msg x ls _ _ hstep0, hfoldE, List.append_assoc]; rfl,
                        by simpa using hoptE⟩⟩
                  · simp at himp
        | rr r =>
          rintro ⟨he1, he1_le, hrep1, hprior1, hopt1, hhv1, rec, hkr, hcr, htr, hne41, hcomp⟩
          dsimp only [sc]
          simp only [Dns.scanSection, hdr]
          have hpos1_val : (core.num.Usize.saturating_add pos tr).val = e1 := by
            rw [core.num.Usize.saturating_add_val_eq, UScalar.max_USize_eq, he1]; exact Nat.min_eq_right (by omega)
          have hpos1_eq : core.num.Usize.saturating_add pos tr = DnsRData.mkUsize e1 :=
            UScalar.eq_of_val_eq (by rw [hpos1_val, DnsRData.mkUsize_val _ (by omega)])
          have he1_ge : pos.val + 11 ≤ e1 := by
            unfold Dns.decodeRecord at hdr; simp only [List.length_map] at hdr
            cases hdn : Dns.decodeName wire(msg.val) tbl msg.val.length pos.val with
            | error _ => rw [hdn] at hdr; simp [Bind.bind, Except.bind] at hdr
            | ok rdn =>
              obtain ⟨nN, eN, tblN⟩ := rdn
              rw [hdn] at hdr; simp only [Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hdr
              by_cases h10 : eN + 10 > msg.val.length
              · rw [ite_eq_left h10] at hdr; cases hdr
              rw [ite_eq_right h10] at hdr
              by_cases hrend : eN + 10 + Dns.be16 wire(msg.val) (eN + 8) > msg.val.length
              · rw [ite_eq_left hrend] at hdr; cases hdr
              rw [ite_eq_right hrend] at hdr
              by_cases hoptk : Dns.be16 wire(msg.val) eN = Dns.RRType.opt
              · rw [ite_eq_left (by simp [hoptk])] at hdr
                by_cases hrt : Dns.octet wire(msg.val) pos.val = 0
                · rw [ite_eq_right (by simp [hrt])] at hdr
                  cases hdo : Dns.decodeOptions wire(msg.val) _ _ <;> rw [hdo] at hdr <;> simp [pure, Except.pure] at hdr
                · rw [ite_eq_left (by simp [hrt])] at hdr; cases hdr
              · rw [ite_eq_right (by simp [hoptk])] at hdr
                cases hdrd : Dns.decodeRData wire(msg.val) true tblN _ _ _ with
                | error _ => rw [hdrd] at hdr; simp at hdr
                | ok _ =>
                  rw [hdrd] at hdr; simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hdr
                  obtain ⟨-, rfl, -⟩ := hdr
                  obtain ⟨hlt_dn, -, -⟩ := DnsRData.decodeName_bounds wire(msg.val) tbl msg.val.length pos.val h12 hprior nN eN tblN hdn
                  omega
          have hfuel_ls_rr : msg.val.length - e1 + 1 ≤ ls.length := by
            have hfl : msg.val.length - pos.val + 1 ≤ ls.length + 1 := hfuel
            omega
          obtain ⟨hnext, hdone_iff, hdone_props, hcont_props⟩ :=
            completed_to_next msg m m1 (.Record (DnsRData.secOf m.section.val) rec) tbl1
              (DnsRData.mkUsize e1) 0 c1 c2 c3 optSeen (by decide) hc1 hc2 hc3 hcs
              (by rw [DnsRData.mkUsize_val _ (by omega)]; omega)
              (by rw [DnsRData.mkUsize_val _ (by omega)]; exact he1_le) hmax hrep1
              (by rw [DnsRData.mkUsize_val _ (by omega)]; exact hprior1)
              (by simpa [hopt] using hcomp) (by omega) (by rw [hsec_eq]; exact hcnt_nz)
          have hrm1 : RecordsMatch msg (DnsRData.secOf sec) [.Record (DnsRData.secOf sec) rec] [.rr r] := by
            simp [RecordsMatch, hne41, hkr, hcr, htr]
          have hsec_rec : DnsRData.secOf m.section.val = DnsRData.secOf sec := by rw [hsec_eq]
          rw [hsec_rec] at hnext
          let c1' := if sec = 1 then c1 - 1 else c1
          let c2' := if sec = 2 then c2 - 1 else c2
          let c3' := if sec = 3 then c3 - 1 else c3
          have hc_eqs : (if sec = 1 then c1' else if sec = 2 then c2' else c3') = k ∧
              (sec > 1 → c1' = 0) ∧ (sec > 2 → c2' = 0) := by
            have hs_cases : sec = 1 ∨ sec = 2 ∨ sec = 3 := by omega
            rcases hs_cases with rfl | rfl | rfl
            · simp only [c1', c2', c3', ↓reduceIte] at hsec_k ⊢
              exact ⟨by omega, fun h => by omega, fun h => by omega⟩
            · simp only [c1', c2', c3', show (2 : Nat) ≠ 1 by decide, ↓reduceIte] at hsec_k ⊢
              exact ⟨by omega, fun _ => hc10 (by decide), fun h => by omega⟩
            · simp only [c1', c2', c3', show (3 : Nat) ≠ 1 by decide, show (3 : Nat) ≠ 2 by decide, ↓reduceIte] at hsec_k ⊢
              exact ⟨by omega, fun _ => hc10 (by decide), fun _ => hc20 (by decide)⟩
          cases k with
          | zero =>
            simp only [Dns.decodeRecords, Dns.scanSection, pure, Except.pure, Dns.optCount,
              List.filter_cons, List.filter_nil, Bool.false_eq_true, ↓reduceIte, List.length_nil,
              show ¬ (0 > 0) by decide, and_false, false_or,
              show ¬ ((if optSeen then 1 else 0) + 0 > 1) by cases optSeen <;> decide,
              Bool.or_false]
            have hrem_zero : (sec = 1 ∧ c2 = 0 ∧ c3 = 0) ∨ (sec = 2 ∧ c3 = 0) ∨ sec = 3 ↔
                ¬ ((sec ≤ 0 ∧ (if sec = 0 then 0 - 1 else 0) ≠ 0) ∨
                   (sec ≤ 1 ∧ c1' ≠ 0) ∨ (sec ≤ 2 ∧ c2' ≠ 0) ∨ (sec ≤ 3 ∧ c3' ≠ 0)) := by
              have hs_cases : sec = 1 ∨ sec = 2 ∨ sec = 3 := by omega
              rcases hs_cases with rfl | rfl | rfl <;> simp [c1', c2', c3'] at hc_eqs ⊢ <;> omega
            by_cases hall0 : (sec = 1 ∧ c2 = 0 ∧ c3 = 0) ∨ (sec = 2 ∧ c3 = 0) ∨ sec = 3
            · have hdone : m1.stage = .Done := hdone_iff.mpr (by rw [hsec_eq]; exact hrem_zero.mp hall0)
              have hstep0 : parseStep msg (pos, m, evs, none, false) x =
                  ok (DnsRData.mkUsize e1, { m1 with out := none },
                    evs ++ [.Record (DnsRData.secOf sec) rec], none, true) := by
                simp [parseStep, hrun, bind_tc_ok, hpos1_eq, hnext, hdone]
              refine ⟨he1_le, ls, [.Record (DnsRData.secOf sec) rec], DnsRData.mkUsize e1,
                { m1 with out := none }, hrm1, DnsRData.mkUsize_val _ (by omega),
                (fun _ _ _ h => by simp [Dns.recoverAdditionalOpt] at h),
                Or.inl ⟨hall0, by rw [fold_step_cons msg x ls _ _ hstep0, fold_stopped msg ls _ rfl],
                  by simpa using (hdone_props hdone).2.2.2⟩⟩
            · have hmore : (sec = 1 ∧ (c2 > 0 ∨ c3 > 0)) ∨ (sec = 2 ∧ c3 > 0) := by
                have hs_cases : sec = 1 ∨ sec = 2 ∨ sec = 3 := by omega
                rcases hs_cases with rfl | rfl | rfl <;> simp at hall0 ⊢ <;> omega
              have hndone : m1.stage ≠ .Done := by
                simp only [ne_eq, hdone_iff, hsec_eq]; intro h; exact hall0 (hrem_zero.mpr h)
              have hstep0 : parseStep msg (pos, m, evs, none, false) x =
                  ok (DnsRData.mkUsize e1, { m1 with out := none },
                    evs ++ [.Record (DnsRData.secOf sec) rec], none, false) := by
                simp [parseStep, hrun, bind_tc_ok, hpos1_eq, hnext, hndone]
              obtain ⟨hready1, hge1, hzeros⟩ := hcont_props hndone
              rw [hsec_eq] at hge1 hzeros
              change sec ≤ m1.section.val at hge1
              have hsec_gt : sec < m1.section.val := by
                by_contra hle_s
                have heq_s : ({ m1 with out := none } : RM).section.val = sec := by change m1.section.val = sec; omega
                have hst1 := hready1.next_stage
                rw [heq_s] at hst1
                simp only [show sec ≠ 4 by omega, ↓reduceIte] at hst1
                have hc_zero : (({ m1 with out := none } : RM).counts.val[sec]!).val = 0 := by
                  rw [hready1.counts_eq]
                  have hs_cases : sec = 1 ∨ sec = 2 ∨ sec = 3 := by omega
                  rcases hs_cases with rfl | rfl | rfl
                  · simp [hsec_eq, mkU16_val _ (by omega : c1 - 1 < 2 ^ 16)]; simp [c1'] at hc_eqs; omega
                  · simp [hsec_eq, mkU16_val _ (by omega : c2 - 1 < 2 ^ 16)]; simp [c2'] at hc_eqs; omega
                  · simp [hsec_eq, mkU16_val _ (by omega : c3 - 1 < 2 ^ 16)]; simp [c3'] at hc_eqs; omega
                exact hst1.2.2.1 hc_zero
              have hsec_le3 : m1.section.val ≤ 3 := by
                have hst1 := hready1.next_stage
                by_cases h4 : ({ m1 with out := none } : RM).section.val = 4
                · rw [h4] at hst1; simp at hst1; exact absurd hst1 hndone
                · simp only [h4, ↓reduceIte] at hst1
                  have hlt4' : m1.section.val < 4 := hst1.1
                  omega
              have hready1' : Ready msg { m1 with out := none } tbl1 (DnsRData.mkUsize e1)
                  m1.section.val 0 0 (if sec = 1 then c2 else 0) c3 optSeen := by
                have hs_cases : sec = 1 ∨ sec = 2 := by rcases hmore with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
                have heq0 : (if m.section.val = 0 then 0 - 1 else 0) = 0 := by rw [hsec_eq]; simp [show sec ≠ 0 by omega]
                rcases hs_cases with rfl | rfl
                · have heq1 : (if m.section.val = 1 then c1 - 1 else c1) = 0 := by rw [hsec_eq]; exact hc_eqs.1
                  have heq2 : (if m.section.val = 2 then c2 - 1 else c2) = c2 := by rw [hsec_eq]; simp
                  have heq3 : (if m.section.val = 3 then c3 - 1 else c3) = c3 := by rw [hsec_eq]; simp
                  rw [heq0, heq1, heq2, heq3] at hready1
                  simp only [↓reduceIte]; exact hready1
                · have heq1 : (if m.section.val = 1 then c1 - 1 else c1) = 0 := by rw [hsec_eq]; simp [hc10 (by omega)]
                  have heq2 : (if m.section.val = 2 then c2 - 1 else c2) = 0 := by rw [hsec_eq]; exact hc_eqs.1
                  have heq3 : (if m.section.val = 3 then c3 - 1 else c3) = c3 := by rw [hsec_eq]; simp
                  rw [heq0, heq1, heq2, heq3] at hready1
                  simp only [show (2 : Nat) ≠ 1 by decide, ↓reduceIte]; exact hready1
              refine ⟨he1_le, ls, [.Record (DnsRData.secOf sec) rec], DnsRData.mkUsize e1,
                { m1 with out := none }, hrm1, DnsRData.mkUsize_val _ (by omega),
                (fun _ _ _ h => by simp [Dns.recoverAdditionalOpt] at h),
                Or.inr ⟨hmore, hfuel_ls_rr, fold_step_cons msg x ls _ _ hstep0, m1.section.val, hsec_gt, hsec_le3,
                  ?_, ?_, ?_, by simpa using hready1'⟩⟩
              · intro hs1' hc2p; by_contra hne2
                have := hzeros 2 (by omega) (by simp; omega); simp [hs1'] at this; omega
              · intro hs1' hc20 hc3p
                have hne2 : m1.section.val ≠ 2 := by
                  intro h2; have hst1 := hready1'.next_stage
                  rw [h2] at hst1; simp [hready1'.counts_eq, hs1', hc20, mkU16_val 0 (by decide)] at hst1
                omega
              · intro hs2' _; omega
          | succ k' =>
            have hndone : m1.stage ≠ .Done := by
              simp only [ne_eq, hdone_iff, hsec_eq]
              have hs_cases : sec = 1 ∨ sec = 2 ∨ sec = 3 := by omega
              rcases hs_cases with rfl | rfl | rfl <;> simp [c1', c2', c3'] at hc_eqs ⊢ <;> omega
            have hstep0 : parseStep msg (pos, m, evs, none, false) x =
                ok (DnsRData.mkUsize e1, { m1 with out := none },
                  evs ++ [.Record (DnsRData.secOf sec) rec], none, false) := by
              simp [parseStep, hrun, bind_tc_ok, hpos1_eq, hnext, hndone]
            obtain ⟨hready1, hge1, hzeros⟩ := hcont_props hndone
            rw [hsec_eq] at hge1 hzeros
            have hsec_same : ({ m1 with out := none } : RM).section.val = sec := by
              by_contra hne
              have := hzeros sec (le_refl _) (by omega)
              have hs_cases : sec = 1 ∨ sec = 2 ∨ sec = 3 := by omega
              rcases hs_cases with rfl | rfl | rfl <;> simp [c1', c2', c3'] at hc_eqs this <;> omega
            rw [hsec_same] at hready1
            have hready1' : Ready msg { m1 with out := none } tbl1 (DnsRData.mkUsize e1)
                sec 0 c1' c2' c3' optSeen := by
              have heq0 : (if m.section.val = 0 then 0 - 1 else 0) = 0 := by rw [hsec_eq]; simp [show sec ≠ 0 by omega]
              have heq1 : (if m.section.val = 1 then c1 - 1 else c1) = c1' := by rw [hsec_eq]
              have heq2 : (if m.section.val = 2 then c2 - 1 else c2) = c2' := by rw [hsec_eq]
              have heq3 : (if m.section.val = 3 then c3 - 1 else c3) = c3' := by rw [hsec_eq]
              rw [heq0, heq1, heq2, heq3] at hready1; exact hready1
            have hih := ih ls (DnsRData.mkUsize e1) { m1 with out := none } tbl1
              (evs ++ [.Record (DnsRData.secOf sec) rec]) c1' c2' c3' optSeen
              (by omega) (by dsimp only [c1']; split_ifs <;> omega)
              (by dsimp only [c2']; split_ifs <;> omega) (by dsimp only [c3']; split_ifs <;> omega)
              hc_eqs.1 hc_eqs.2.1 hc_eqs.2.2 hopt_lt
              (by rw [DnsRData.mkUsize_val _ (by omega)]; exact hfuel_ls_rr) (fun _ => hready1') (by omega)
            rw [DnsRData.mkUsize_val _ (by omega)] at hih
            cases hdrest : Dns.decodeRecords wire(msg.val) true (k' + 1) tbl1 e1 with
            | error errRest =>
              rw [hdrest] at hih
              obtain ⟨posF, pF, evsR, errF, hfoldF, hoptF', hrecOpt, hallRec⟩ := hih
              refine ⟨posF, pF, .Record (DnsRData.secOf sec) rec :: evsR, errF,
                by rw [fold_step_cons msg x ls _ _ hstep0, hfoldF, List.append_assoc]; rfl,
                hoptF',
                fun hs3' hoptF'' hsc1 o ho => ?_,
                fun e he => Or.elim (List.mem_cons.mp he) (fun h => by rw [h]; trivial) (hallRec e)⟩
              exact firstOptRec_cons msg _ evsR o (notAdditionalOpt_of_kind _ rec hne41)
                (hrecOpt hs3' hoptF'' hsc1 o ho)
            | ok rrest =>
              obtain ⟨rs2, e2, tbl2⟩ := rrest
              rw [hdrest] at hih
              have hoc_rr : Dns.optCount (.rr r :: rs2) = Dns.optCount rs2 := by
                simp [Dns.optCount]
              simp only [pure, Except.pure, hoc_rr] at hih ⊢
              by_cases hopt_err : (sec < 3 ∧ Dns.optCount rs2 > 0) ∨
                  (sec = 3 ∧ (if optSeen then 1 else 0) + Dns.optCount rs2 > 1)
              · rw [ite_eq_left hopt_err] at hih ⊢
                obtain ⟨posF, pF, evsR, errF, hfoldF, hoptT, hallRec⟩ := hih
                exact ⟨posF, pF, .Record (DnsRData.secOf sec) rec :: evsR, errF,
                  by rw [fold_step_cons msg x ls _ _ hstep0, hfoldF, List.append_assoc]; rfl, hoptT,
                  fun e he => Or.elim (List.mem_cons.mp he) (fun h => by rw [h]; trivial) (hallRec e)⟩
              · rw [ite_eq_right hopt_err] at hih ⊢
                obtain ⟨he2_le, lRem, evsR, posE, mE, hrm2, hposE, hrecOpt, hcases⟩ := hih
                refine ⟨he2_le, lRem, .Record (DnsRData.secOf sec) rec :: evsR, posE, mE,
                  recordsMatch_append msg (DnsRData.secOf sec) [.Record (DnsRData.secOf sec) rec] [.rr r] evsR rs2 hrm1 hrm2,
                  hposE,
                  fun hs3' hoptF'' o ho =>
                    firstOptRec_cons msg _ evsR o (notAdditionalOpt_of_kind _ rec hne41)
                      (hrecOpt hs3' hoptF'' o ho),
                  ?_⟩
                rcases hcases with ⟨hall0, hfoldE, hoptE⟩ | ⟨hmore, hfl, hfoldE, secN, hgt, hle3, h12', h13', h23', hrN⟩
                · left
                  refine ⟨by
                      rcases hall0 with ⟨rfl, h2, h3⟩ | ⟨rfl, h3⟩ | rfl
                      · left; simp [c2', c3'] at h2 h3; exact ⟨rfl, h2, h3⟩
                      · right; left; simp [c3'] at h3; exact ⟨rfl, h3⟩
                      · right; right; rfl,
                    by rw [fold_step_cons msg x ls _ _ hstep0, hfoldE, List.append_assoc]; rfl, hoptE⟩
                · right
                  refine ⟨by
                      rcases hmore with ⟨rfl, h23⟩ | ⟨rfl, h3⟩
                      · left; simp [c2', c3'] at h23; exact ⟨rfl, h23⟩
                      · right; simp [c3'] at h3; exact ⟨rfl, h3⟩,
                    hfl, by rw [fold_step_cons msg x ls _ _ hstep0, hfoldE, List.append_assoc]; rfl,
                    secN, hgt, hle3,
                    fun hs1' hc2p => h12' hs1' (by simp [c2', hs1', hc2p]),
                    fun hs1' hc20 hc3p => h13' hs1' (by simp [c2', hs1', hc20]) (by simp [c3', hs1', hc3p]),
                    fun hs2' hc3p => h23' hs2' (by simp [c3', hs2', hc3p]),
                    by
                      rcases hmore with ⟨rfl, _⟩ | ⟨rfl, _⟩
                      · have hc2e : c2' = c2 := by simp [c2']
                        have hc3e : c3' = c3 := by simp [c3']
                        rw [hc2e, hc3e] at hrN; exact hrN
                      · have hc3e : c3' = c3 := by simp [c3']
                        rw [hc3e] at hrN; exact hrN⟩

/-! ## `Dns.RR.RDataValid` for every RR in a `Dns.decode`-valid message -/

theorem rdata_beq_refl (d : Dns.RData) : (d == d) = true := by
  cases d <;> simp [BEq.beq]

theorem be16_lt (M : Dns.Bytes) (i : Nat) : Dns.be16 M i < 2 ^ 16 := by
  unfold Dns.be16 Dns.beNat Dns.slice
  cases h0 : (M.drop i) with
  | nil => decide
  | cons a rest =>
    cases rest with
    | nil =>
      simp only [List.take, List.foldl]
      have := a.toNat_lt; omega
    | cons b _ =>
      simp only [List.take, List.foldl]
      have := a.toNat_lt; have := b.toNat_lt; omega

theorem decodeRecords_rdataValid (M : Dns.Bytes) :
    ∀ (k : Nat) (tbl : Dns.Table) (pos : Nat) (rs : List Dns.AdditionalRecord) (e : Nat) (tbl' : Dns.Table),
      Dns.decodeRecords M false k tbl pos = .ok (rs, e, tbl') →
      ∀ r, .rr r ∈ rs → r.RDataValid := by
  intro k; induction k with
  | zero =>
    intro tbl pos rs e tbl' h r hr
    simp only [Dns.decodeRecords, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -, -⟩ := h; cases hr
  | succ k ih =>
    intro tbl pos rs e tbl' h r hr
    simp only [Dns.decodeRecords, Bind.bind, Except.bind] at h
    cases h1 : Dns.decodeRecord M false tbl pos with
    | error _ => rw [h1] at h; cases h
    | ok r1 =>
      obtain ⟨rec, p1, t1⟩ := r1
      rw [h1] at h; simp only at h
      cases h2 : Dns.decodeRecords M false k t1 p1 with
      | error _ => rw [h2] at h; cases h
      | ok r2 =>
        obtain ⟨rs2, e2, t2⟩ := r2
        rw [h2] at h; simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        rcases List.mem_cons.mp hr with rfl | hr2
        · unfold Dns.decodeRecord at h1
          cases hdn : Dns.decodeName M tbl M.length pos with
          | error _ => rw [hdn] at h1; simp [Bind.bind, Except.bind] at h1
          | ok rdn =>
            obtain ⟨n, eN, tN⟩ := rdn
            rw [hdn] at h1; simp only [Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h1
            by_cases h10 : eN + 10 > M.length
            · rw [ite_eq_left h10] at h1; cases h1
            rw [ite_eq_right h10] at h1
            by_cases hrend : eN + 10 + Dns.be16 M (eN + 8) > M.length
            · rw [ite_eq_left hrend] at h1; cases h1
            rw [ite_eq_right hrend] at h1
            by_cases hoptk : Dns.be16 M eN = Dns.RRType.opt
            · rw [ite_eq_left (by simp [hoptk])] at h1
              by_cases hrt : Dns.octet M pos = 0
              · rw [ite_eq_right (by simp [hrt])] at h1
                cases hdo : Dns.decodeOptions M _ _ <;> rw [hdo] at h1 <;> simp [pure, Except.pure] at h1
              · rw [ite_eq_left (by simp [hrt])] at h1; cases h1
            · rw [ite_eq_right (by simp [hoptk])] at h1
              cases hdrd : Dns.decodeRData M false tN
                (Dns.rdataFormat (Dns.be16 M eN) (Dns.be16 M (eN + 2)))
                (eN + 10) (eN + 10 + Dns.be16 M (eN + 8)) with
              | error _ => rw [hdrd] at h1; simp at h1
              | ok vrd =>
                obtain ⟨rd, tR⟩ := vrd
                rw [hdrd] at h1; simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq,
                  Dns.AdditionalRecord.rr.injEq] at h1
                obtain ⟨rfl, -, -⟩ := h1
                have hbt : (Dns.bits 16 (Dns.be16 M eN)).val = Dns.be16 M eN := by
                  have hlt := be16_lt M eN; simp [Dns.bits, Nat.mod_eq_of_lt (by omega : Dns.be16 M eN < 65536)]
                have hbc : (Dns.bits 16 (Dns.be16 M (eN + 2))).val = Dns.be16 M (eN + 2) := by
                  have hlt := be16_lt M (eN + 2); simp [Dns.bits, Nat.mod_eq_of_lt (by omega : Dns.be16 M (eN + 2) < 65536)]
                exact ⟨M, tN, eN + 10, eN + 10 + Dns.be16 M (eN + 8), by rw [hbt, hbc, hdrd]; exact rdata_beq_refl rd⟩
        · exact ih t1 p1 rs2 e2 t2 h2 r hr2

theorem decode_rr_rdataValid (M : Dns.Bytes) (m : Dns.Message)
    (h : Dns.decode M = .ok m) :
    ∀ r ∈ m.records, r.RDataValid := by
  unfold Dns.decode Dns.decodeWith at h
  simp only [Bind.bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  by_cases h12 : M.length < 12
  · rw [ite_eq_left h12] at h; cases h
  rw [ite_eq_right h12] at h
  cases hq : Dns.decodeQuestions M (Dns.be16 M 4) [] 12 with
  | error _ => rw [hq] at h; cases h
  | ok rq =>
    obtain ⟨qs, p1, t1⟩ := rq; rw [hq] at h; simp only at h
    cases han : Dns.decodeRecords M false (Dns.be16 M 6) t1 p1 with
    | error _ => rw [han] at h; cases h
    | ok ran =>
      obtain ⟨anRaw, p2, t2⟩ := ran; rw [han] at h; simp only at h
      cases hpan : Dns.plainRRs anRaw with
      | error _ => rw [hpan] at h; cases h
      | ok an =>
        rw [hpan] at h; simp only at h
        cases hns : Dns.decodeRecords M false (Dns.be16 M 8) t2 p2 with
        | error _ => rw [hns] at h; cases h
        | ok rns =>
          obtain ⟨nsRaw, p3, t3⟩ := rns; rw [hns] at h; simp only at h
          cases hpns : Dns.plainRRs nsRaw with
          | error _ => rw [hpns] at h; cases h
          | ok ns =>
            rw [hpns] at h; simp only at h
            cases har : Dns.decodeRecords M false (Dns.be16 M 10) t3 p3 with
            | error _ => rw [har] at h; cases h
            | ok rar =>
              obtain ⟨ar, p4, t4⟩ := rar; rw [har] at h; simp only at h
              by_cases hoc : Dns.optCount ar > 1
              · rw [ite_eq_left hoc] at h; cases h
              rw [ite_eq_right hoc] at h
              by_cases htr : p4 ≠ M.length
              · rw [ite_eq_left htr] at h; cases h
              rw [ite_eq_right htr] at h
              simp only [Except.ok.injEq] at h; subst h
              intro r hr
              simp [Dns.Message.records, Dns.Message.additionalRRs] at hr
              rcases hr with hmem | hmem | ⟨arE, harE, hmap⟩
              · have := plainRRs_map_rr anRaw an hpan
                exact decodeRecords_rdataValid M _ _ _ _ _ _ han r (by rw [this]; exact List.mem_map_of_mem hmem)
              · have := plainRRs_map_rr nsRaw ns hpns
                exact decodeRecords_rdataValid M _ _ _ _ _ _ hns r (by rw [this]; exact List.mem_map_of_mem hmem)
              · cases arE with
                | opt _ => cases hmap
                | rr rr =>
                  simp only [Option.some.injEq] at hmap; subst hmap
                  exact decodeRecords_rdataValid M _ _ _ _ _ _ har rr harE

/-- Clean helper for `Dns.optScan` once Question, Answer, and Authority sections decode cleanly. -/
theorem optScan_of_sections (M : Dns.Bytes) (h12 : ¬ M.length < 12)
    (qs : List Dns.Question) (p1 : Nat) (t1 : Dns.Table)
    (hq : Dns.decodeQuestions M (Dns.be16 M 4) [] 12 = .ok (qs, p1, t1))
    (anRaw : List Dns.AdditionalRecord) (p2 : Nat) (t2 : Dns.Table)
    (han : Dns.decodeRecords M true (Dns.be16 M 6) t1 p1 = .ok (anRaw, p2, t2))
    (nsRaw : List Dns.AdditionalRecord) (p3 : Nat) (t3 : Dns.Table)
    (hns : Dns.decodeRecords M true (Dns.be16 M 8) t2 p2 = .ok (nsRaw, p3, t3)) :
    (Dns.optScan true M).count =
      Dns.optCount anRaw + Dns.optCount nsRaw +
        (Dns.scanSection M true true (Dns.be16 M 10) t3 p3).1 := by
  have hsc1 := scanSection_of_ok M true false (Dns.be16 M 6) t1 p1 anRaw p2 t2 han
  have hsc2 := scanSection_of_ok M true false (Dns.be16 M 8) t2 p2 nsRaw p3 t3 hns
  unfold Dns.optScan
  simp only [h12, ↓reduceIte, hq]
  cases hs1 : Dns.scanSection M true false (Dns.be16 M 6) t1 p1 with
  | mk n1 r1 =>
    cases r1 with
    | mk x1 o1 =>
      rw [hs1] at hsc1; simp only at hsc1; obtain ⟨rfl, rfl⟩ := hsc1
      dsimp only
      cases hs2 : Dns.scanSection M true false (Dns.be16 M 8) t2 p2 with
      | mk n2 r2 =>
        cases r2 with
        | mk x2 o2 =>
          rw [hs2] at hsc2; simp only at hsc2; obtain ⟨rfl, rfl⟩ := hsc2
          rfl

/-! ## Master whole-message parsing theorem (`parse_message_full`) -/

/-- Master whole-message characterization of `Message::parser` + `ReadMessage::{run, next, end, opt_present}`
across ALL byte slices `msg` with `msg.val.length + 65600 ≤ Usize.max`. -/
theorem parse_message_full (msg : Slice U8) (hmax : msg.val.length + 65600 ≤ Usize.max) :
    ∃ p0 posF pF evs errOpt,
      dns_message.Message.parser = ok p0 ∧
      List.foldlM (parseStep msg) (0#usize, p0, [], none, false) (List.range (msg.val.length + 2)) =
        ok (posF, pF, evs, errOpt, true) ∧
      -- (1) Exact `opt_present` equivalence against `Dns.optScan true` on 100% of inputs:
      dns_message.ReadMessage.opt_present pF =
        ok (decide ((Dns.optScan true wire(msg.val)).count > 0)) ∧
      -- (2) Exact acceptance iff `Dns.decodeLenient` succeeds (with full field match):
      (match Dns.decodeLenient wire(msg.val) with
       | .ok m =>
         errOpt = none ∧ posF.val = msg.val.length ∧
         ∃ h evsQ evsAn evsNs evsAr,
           evs = .Header h :: (evsQ ++ evsAn ++ evsNs ++ evsAr) ∧
           Dns.decodeHeader wire(msg.val) = m.header ∧
           QuestionsMatch msg evsQ m.question ∧
           (∀ qev rest, evsQ = .Question qev :: rest → qev.name.wire.start.val = 12) ∧
           RecordsMatch msg .Answer evsAn (m.answer.map .rr) ∧
           RecordsMatch msg .Authority evsNs (m.authority.map .rr) ∧
           RecordsMatch msg .Additional evsAr m.additional ∧
           Dns.plainRRs (m.answer.map .rr) = .ok m.answer ∧
           Dns.plainRRs (m.authority.map .rr) = .ok m.authority ∧
           Dns.optCount m.additional ≤ 1
       | .error _ =>
         errOpt.isSome = true ∨ posF.val ≠ msg.val.length ∨ evs = []) ∧
      -- (3) Questions match `Dns.receivedQuestions`:
      (12 ≤ msg.val.length →
        match Dns.receivedQuestions wire(msg.val) with
        | some qs =>
          ∃ h evsQ rest, evs = .Header h :: (evsQ ++ rest) ∧
            evsQ.length = qs.length ∧ QuestionsMatch msg evsQ qs ∧
            (∀ qev rest', evsQ = .Question qev :: rest' → qev.name.wire.start.val = 12) ∧
            (∀ e ∈ rest, match e with | .Record _ _ => True | _ => False)
        | none =>
          errOpt.isSome = true ∧
          (∀ e ∈ evs, match e with | .Record _ _ => False | _ => True) ∧
          ∃ h evsQ, evs = .Header h :: evsQ ∧ evsQ.length < Dns.be16 wire(msg.val) 4) ∧
      -- (4) Recovered OPT matches `Dns.recoveredOpt`, the first OPT event of the additional section:
      (∀ o, Dns.recoveredOpt true wire(msg.val) = some o →
        dns_message.ReadMessage.opt_present pF = ok true ∧
        FirstOptRec msg evs o) := by
  have hrange_cons : ∀ n, ∃ x xs, List.range (n + 1) = x :: xs ∧ xs.length = n := by
    intro n; cases h : List.range (n + 1) with
    | nil => have := congrArg List.length h; simp at this
    | cons x xs =>
      have := congrArg List.length h; simp at this
      exact ⟨x, xs, rfl, this.symm⟩
  -- Case A: Empty slice (`msg.val.length = 0`)
  by_cases h0 : msg.val.length = 0
  · obtain ⟨p0, hp0, hrun, hnext, hend, hopt⟩ := header_stage_empty msg h0
    obtain ⟨x, xs, hrg, -⟩ := hrange_cons (msg.val.length + 1)
    have hdrop0 : Slice.drop msg 0#usize = msg := by apply Slice.ext; simp [Slice.drop]
    have hsat0_0 : core.num.Usize.saturating_add 0#usize 0#usize = 0#usize := by
      apply UScalar.eq_of_val_eq
      simp [core.num.Usize.saturating_add_val_eq, UScalar.max_USize_eq]
    have hstep0 : parseStep msg (0#usize, p0, [], none, false) x = ok (0#usize, p0, [], none, true) := by
      simp [parseStep, hdrop0, hrun, bind_tc_ok, hsat0_0, hnext, hend]
    refine ⟨p0, 0#usize, p0, [], none, hp0, by rw [hrg, fold_step_cons msg x xs _ _ hstep0, fold_stopped msg xs _ rfl],
      ?_, ?_, fun h12 => by omega, fun o ho => ?_⟩
    · simp [Dns.optScan, h0, hopt]
    · simp [Dns.decodeLenient, Dns.decodeWith, h0, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
    · simp [Dns.recoveredOpt, h0] at ho
  -- Case B: Short header (`1 ≤ msg.val.length < 12`)
  by_cases h12 : msg.val.length < 12
  · obtain ⟨p0, tf, p1, hp0, hrun, htfv, hnext, hend, hopt⟩ := header_stage_short msg (by omega) h12
    obtain ⟨x, xs, hrg, -⟩ := hrange_cons (msg.val.length + 1)
    have hdrop0 : Slice.drop msg 0#usize = msg := by apply Slice.ext; simp [Slice.drop]
    have hstep0 : parseStep msg (0#usize, p0, [], none, false) x =
        ok (core.num.Usize.saturating_add 0#usize tf, { p1 with stage := .Done }, [], some (.Shape .Cut), true) := by
      simp [parseStep, hdrop0, hrun, bind_tc_ok, hnext, hend]
    refine ⟨p0, core.num.Usize.saturating_add 0#usize tf, { p1 with stage := .Done }, [], some (.Shape .Cut), hp0,
      by rw [hrg, fold_step_cons msg x xs _ _ hstep0, fold_stopped msg xs _ rfl],
      ?_, ?_, fun h => by omega, fun o ho => ?_⟩
    · simp [Dns.optScan, h12, hopt]
    · simp [Dns.decodeLenient, Dns.decodeWith, h12, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
    · simp [Dns.recoveredOpt, h12] at ho
  -- Case C: Full header (`12 ≤ msg.val.length`)
  have h12le : 12 ≤ msg.val.length := by omega
  obtain ⟨p0, hp0, hdr, s', c, p1, hrunH, hdh, hid, hcs_map, hs'_adv,
    hoff1, hcs1, hsec1, hst1, hscan1, hhv1, hopt1, hrep1, hout1⟩ :=
    header_stage_full msg h12le (by omega)
  obtain ⟨xH, xsH, hrgH, hlenH⟩ := hrange_cons (msg.val.length + 1)
  have hdrop0 : Slice.drop msg 0#usize = msg := by apply Slice.ext; simp [Slice.drop]
  have hsat0_12 : core.num.Usize.saturating_add 0#usize 12#usize = 12#usize := by
    apply UScalar.eq_of_val_eq
    rw [core.num.Usize.saturating_add_val_eq, UScalar.max_USize_eq]; simp; scalar_tac
  let c0 := Dns.be16 wire(msg.val) 4
  let c1 := Dns.be16 wire(msg.val) 6
  let c2 := Dns.be16 wire(msg.val) 8
  let c3 := Dns.be16 wire(msg.val) 10
  have hc0_lt : c0 < 2 ^ 16 := be16_lt wire(msg.val) 4
  have hc1_lt : c1 < 2 ^ 16 := be16_lt wire(msg.val) 6
  have hc2_lt : c2 < 2 ^ 16 := be16_lt wire(msg.val) 8
  have hc3_lt : c3 < 2 ^ 16 := be16_lt wire(msg.val) 10
  have hcs1_eq : p1.counts.val =
      [DnsRData.mkU16 c0, DnsRData.mkU16 c1, DnsRData.mkU16 c2, DnsRData.mkU16 c3] := by
    rw [hcs1]
    have hmap := hcs_map
    simp only [List.map_cons, List.map_nil] at hmap
    cases hc_val : c.val with
    | nil => rw [hc_val] at hmap; simp at hmap
    | cons u0 r0 =>
      cases r0 with
      | nil => rw [hc_val] at hmap; simp at hmap
      | cons u1 r1 =>
        cases r1 with
        | nil => rw [hc_val] at hmap; simp at hmap
        | cons u2 r2 =>
          cases r2 with
          | nil => rw [hc_val] at hmap; simp at hmap
          | cons u3 r3 =>
            cases r3 with
            | cons _ _ => rw [hc_val] at hmap; simp at hmap
            | nil =>
              rw [hc_val] at hmap; simp only [List.map_cons, List.map_nil, List.cons.injEq] at hmap
              obtain ⟨hu0, hu1, hu2, hu3, -⟩ := hmap
              simp only [List.cons.injEq]
              exact ⟨UScalar.eq_of_val_eq (by rw [hu0, mkU16_val c0 hc0_lt]),
                UScalar.eq_of_val_eq (by rw [hu1, mkU16_val c1 hc1_lt]),
                UScalar.eq_of_val_eq (by rw [hu2, mkU16_val c2 hc2_lt]),
                UScalar.eq_of_val_eq (by rw [hu3, mkU16_val c3 hc3_lt]), trivial⟩
  have hc_val_eq : c.val =
      [DnsRData.mkU16 c0, DnsRData.mkU16 c1, DnsRData.mkU16 c2, DnsRData.mkU16 c3] := by
    rw [← hcs1]; exact hcs1_eq
  have hnextH := next_some p1 _ hout1
  -- Case C1: All four counts are 0 (`4 ≤ s'.val`)!
  by_cases hall0 : c0 = 0 ∧ c1 = 0 ∧ c2 = 0 ∧ c3 = 0
  · obtain ⟨hc00, hc10, hc20, hc30⟩ := hall0
    have hs'_ge4 : 4 ≤ s'.val := by
      rw [hs'_adv]
      by_contra hlt4
      have hnz := DnsRData.nextSection_nz c 0 (by omega)
      rw [hc_val_eq] at hnz
      have : DnsRData.nextSection c 0 = 0 ∨ DnsRData.nextSection c 0 = 1 ∨
          DnsRData.nextSection c 0 = 2 ∨ DnsRData.nextSection c 0 = 3 := by omega
      rcases this with h | h | h | h
      · rw [h, hc00] at hnz
        simp only [List.getElem!_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some] at hnz
        exact hnz (by decide)
      · rw [h, hc10] at hnz
        simp only [List.getElem!_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some] at hnz
        exact hnz (by decide)
      · rw [h, hc20] at hnz
        simp only [List.getElem!_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some] at hnz
        exact hnz (by decide)
      · rw [h, hc30] at hnz
        simp only [List.getElem!_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some] at hnz
        exact hnz (by decide)
    have hstepH : parseStep msg (0#usize, p0, [], none, false) xH =
        ok (12#usize, { p1 with out := none }, [.Header hdr], none, true) := by
      simp [parseStep, hdrop0, hrunH, bind_tc_ok, hsat0_12, hnextH, hs'_ge4]
    refine ⟨p0, 12#usize, { p1 with out := none }, [.Header hdr], none, hp0,
      by rw [hrgH, fold_step_cons msg xH xsH _ _ hstepH, fold_stopped msg xsH _ rfl],
      ?_, ?_, ?_, ?_⟩
    · rw [opt_present_eq]; simp [hopt1, hhv1, Dns.optScan, show ¬ msg.val.length < 12 by omega,
        show Dns.be16 wire(msg.val) 4 = 0 from hc00, show Dns.be16 wire(msg.val) 6 = 0 from hc10,
        show Dns.be16 wire(msg.val) 8 = 0 from hc20, show Dns.be16 wire(msg.val) 10 = 0 from hc30,
        Dns.decodeQuestions, Dns.scanSection, pure, Except.pure]
    · unfold Dns.decodeLenient Dns.decodeWith
      simp only [List.length_map, show ¬ msg.val.length < 12 by omega, ↓reduceIte,
        show Dns.be16 wire(msg.val) 4 = 0 from hc00, show Dns.be16 wire(msg.val) 6 = 0 from hc10,
        show Dns.be16 wire(msg.val) 8 = 0 from hc20, show Dns.be16 wire(msg.val) 10 = 0 from hc30,
        Dns.decodeQuestions, Dns.decodeRecords, Dns.plainRRs, Dns.optCount,
        List.filter_nil, List.length_nil, show ¬ (0 > 1) by decide,
        Bind.bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
      by_cases h12eq : 12 = msg.val.length
      · rw [ite_eq_right (not_not.mpr h12eq)]
        exact ⟨by simp, by simp [h12eq], hdr, [], [], [], [], rfl, rfl, trivial, (fun _ _ h => by cases h), trivial, trivial, trivial, rfl, rfl, by simp [Dns.optCount]⟩
      · rw [ite_eq_left h12eq]
        right; left; exact h12eq
    · intro _
      simp only [Dns.receivedQuestions, show Dns.be16 wire(msg.val) 4 = 0 from hc00,
        Dns.decodeQuestions, pure, Except.pure]
      exact ⟨hdr, [], [], rfl, rfl, trivial, (fun _ _ h => by cases h), fun _ h => by cases h⟩
    · intro o ho
      simp only [Dns.recoveredOpt, List.length_map, show ¬ msg.val.length < 12 by omega, ↓reduceIte,
        show Dns.be16 wire(msg.val) 4 = 0 from hc00, show Dns.be16 wire(msg.val) 6 = 0 from hc10,
        show Dns.be16 wire(msg.val) 8 = 0 from hc20, show Dns.be16 wire(msg.val) 10 = 0 from hc30,
        Dns.decodeQuestions, Dns.decodeRecords, Dns.optScan, Dns.scanSection, pure, Except.pure] at ho
      cases ho
  -- Case C2: At least one count is non-zero (`s'.val < 4`)!
  · have hsome_pos : c0 > 0 ∨ c1 > 0 ∨ c2 > 0 ∨ c3 > 0 := by omega
    have hallz := DnsRData.nextSection_zero_between c 0
    have hlt4 : s'.val < 4 := by
      rw [hs'_adv]
      by_contra hge4
      rcases hsome_pos with hp | hp | hp | hp
      · have h0 := hallz 0 (by omega) (by omega); rw [hc_val_eq] at h0
        have := congrArg UScalar.val h0; simp [mkU16_val c0 hc0_lt] at this; omega
      · have h0 := hallz 1 (by omega) (by omega); rw [hc_val_eq] at h0
        have := congrArg UScalar.val h0; simp [mkU16_val c1 hc1_lt] at this; omega
      · have h0 := hallz 2 (by omega) (by omega); rw [hc_val_eq] at h0
        have := congrArg UScalar.val h0; simp [mkU16_val c2 hc2_lt] at this; omega
      · have h0 := hallz 3 (by omega) (by omega); rw [hc_val_eq] at h0
        have := congrArg UScalar.val h0; simp [mkU16_val c3 hc3_lt] at this; omega
    have hnot4 : ¬ (4 ≤ s'.val) := by omega
    have hstepH : parseStep msg (0#usize, p0, [], none, false) xH =
        ok (12#usize, { p1 with out := none }, [.Header hdr], none, false) := by
      simp [parseStep, hdrop0, hrunH, bind_tc_ok, hsat0_12, hnextH, hnot4]
    have hnz_sec : (p1.counts.val[p1.section.val]!).val ≠ 0 := by
      have hnz := DnsRData.nextSection_nz c 0 (by rw [← hs'_adv]; exact hlt4)
      rw [hcs1, hsec1, hs'_adv]
      intro h0; exact hnz (UScalar.eq_of_val_eq (by simpa using h0))
    have hreadyH : Ready msg { p1 with out := none } [] 12#usize p1.section.val c0 c1 c2 c3 false := by
      refine ⟨hoff1, by decide, h12le, hrep1, (fun _ h => by cases h), hcs1_eq,
        hc0_lt, hc1_lt, hc2_lt, hc3_lt, hopt1, hhv1, rfl, rfl, ?_⟩
      simp only [show p1.section.val ≠ 4 by rw [hsec1]; omega, ↓reduceIte]
      exact ⟨by rw [hsec1]; exact hlt4, by rw [hst1]; simp [hnot4], hnz_sec, hscan1⟩
    -- Helper to run the record sections (Answer, Authority, Additional) starting from `Ready` at `(sec, 0, c1, c2, c3)`!
    have hrun_sections :
        ∀ (lS : List Nat) (posS : Usize) (mS : RM) (tblS : Dns.Table) (evsQ : List dns_message.Event)
          (qs : List Dns.Question) (secS : Nat),
          c1 > 0 ∨ c2 > 0 ∨ c3 > 0 →
          1 ≤ secS → secS ≤ 3 →
          (c1 > 0 → secS = 1) →
          (c1 = 0 → c2 > 0 → secS = 2) →
          (c1 = 0 → c2 = 0 → c3 > 0 → secS = 3) →
          msg.val.length - posS.val + 1 ≤ lS.length →
          Dns.decodeQuestions wire(msg.val) c0 [] 12 = .ok (qs, posS.val, tblS) →
          evsQ.length = qs.length → QuestionsMatch msg evsQ qs →
          Ready msg mS tblS posS secS 0 c1 c2 c3 false →
          ∃ posF pF evsR errOpt,
            List.foldlM (parseStep msg) (posS, mS, .Header hdr :: evsQ, none, false) lS =
              ok (posF, pF, .Header hdr :: (evsQ ++ evsR), errOpt, true) ∧
            (∀ e ∈ evsR, match e with | .Record _ _ => True | _ => False) ∧
            dns_message.ReadMessage.opt_present pF =
              ok (decide ((Dns.optScan true wire(msg.val)).count > 0)) ∧
            (match Dns.decodeLenient wire(msg.val) with
             | .ok m =>
               errOpt = none ∧ posF.val = msg.val.length ∧
               ∃ evsAn evsNs evsAr,
                 evsR = evsAn ++ evsNs ++ evsAr ∧
                 RecordsMatch msg .Answer evsAn (m.answer.map .rr) ∧
                 RecordsMatch msg .Authority evsNs (m.authority.map .rr) ∧
                 RecordsMatch msg .Additional evsAr m.additional ∧
                 Dns.plainRRs (m.answer.map .rr) = .ok m.answer ∧
                 Dns.plainRRs (m.authority.map .rr) = .ok m.authority ∧
                 Dns.optCount m.additional ≤ 1
             | .error _ => errOpt.isSome = true ∨ posF.val ≠ msg.val.length) ∧
            (∀ o, Dns.recoveredOpt true wire(msg.val) = some o →
              dns_message.ReadMessage.opt_present pF = ok true ∧
              FirstOptRec msg evsR o) := by
      intro lS posS mS tblS evsQ qs secS hposR hs1S hs3S h1S h2S h3S hfuelS hdqS hlenQ hqmS hreadyS
      -- Step 3 helper: run Additional (when `c3 > 0`), given `an` and `ns` already decoded & plain!
      have hrun_add :
          ∀ (l3 : List Nat) (pos3 : Usize) (m3 : RM) (tbl3 : Dns.Table)
            (evsAn evsNs : List dns_message.Event) (an : List Dns.RR) (ns : List Dns.RR),
            c3 > 0 → msg.val.length - pos3.val + 1 ≤ l3.length →
            (∀ e ∈ evsAn, match e with | .Record _ _ => True | _ => False) →
            (∀ e ∈ evsNs, match e with | .Record _ _ => True | _ => False) →
            RecordsMatch msg .Answer evsAn (an.map .rr) →
            RecordsMatch msg .Authority evsNs (ns.map .rr) →
            (∃ anRaw pos2 tbl2, Dns.decodeRecords wire(msg.val) true c1 tblS posS.val = .ok (anRaw, pos2, tbl2) ∧
              Dns.plainRRs anRaw = .ok an ∧
              ∃ nsRaw, Dns.decodeRecords wire(msg.val) true c2 tbl2 pos2 = .ok (nsRaw, pos3.val, tbl3) ∧
                Dns.plainRRs nsRaw = .ok ns) →
            Ready msg m3 tbl3 pos3 3 0 0 0 c3 false →
            ∃ posF pF evsAr errOpt,
              List.foldlM (parseStep msg) (pos3, m3, .Header hdr :: (evsQ ++ evsAn ++ evsNs), none, false) l3 =
                ok (posF, pF, .Header hdr :: (evsQ ++ evsAn ++ evsNs ++ evsAr), errOpt, true) ∧
              (∀ e ∈ evsAr, match e with | .Record _ _ => True | _ => False) ∧
              dns_message.ReadMessage.opt_present pF =
                ok (decide ((Dns.optScan true wire(msg.val)).count > 0)) ∧
              (match Dns.decodeLenient wire(msg.val) with
               | .ok m =>
                 errOpt = none ∧ posF.val = msg.val.length ∧
                 RecordsMatch msg .Answer evsAn (m.answer.map .rr) ∧
                 RecordsMatch msg .Authority evsNs (m.authority.map .rr) ∧
                 RecordsMatch msg .Additional evsAr m.additional ∧
                 Dns.plainRRs (m.answer.map .rr) = .ok m.answer ∧
                 Dns.plainRRs (m.authority.map .rr) = .ok m.authority ∧
                 Dns.optCount m.additional ≤ 1
               | .error _ => errOpt.isSome = true ∨ posF.val ≠ msg.val.length) ∧
              (∀ o, Dns.recoveredOpt true wire(msg.val) = some o →
                dns_message.ReadMessage.opt_present pF = ok true ∧
                FirstOptRec msg evsAr o) := by
        intro l3 pos3 m3 tbl3 evsAn evsNs an ns hc3p hfuel3 hrecAn hrecNs hrmAn hrmNs hprev hready3
        obtain ⟨anRaw, pos2, tbl2, han, hpan, nsRaw, hns, hpns⟩ := hprev
        have han0 : Dns.optCount anRaw = 0 := (plainRRs_ok_iff anRaw).mp ⟨an, hpan⟩
        have hns0 : Dns.optCount nsRaw = 0 := (plainRRs_ok_iff nsRaw).mp ⟨ns, hpns⟩
        have hsc1 := scanSection_of_ok wire(msg.val) true false c1 tblS posS.val anRaw pos2 tbl2 han
        have hsc2 := scanSection_of_ok wire(msg.val) true false c2 tbl2 pos2 nsRaw pos3.val tbl3 hns
        have hoptScan_eq : (Dns.optScan true wire(msg.val)).count =
            (Dns.scanSection wire(msg.val) true true c3 tbl3 pos3.val).1 := by
          unfold Dns.optScan
          simp only [List.length_map, show ¬ msg.val.length < 12 by omega, ↓reduceIte,
            show Dns.be16 wire(msg.val) 4 = c0 from rfl, show Dns.be16 wire(msg.val) 6 = c1 from rfl,
            show Dns.be16 wire(msg.val) 8 = c2 from rfl, show Dns.be16 wire(msg.val) 10 = c3 from rfl,
            hdqS]
          cases hs1' : Dns.scanSection wire(msg.val) true false c1 tblS posS.val with
          | mk n1 r1 =>
            cases r1 with
            | mk x1 o1 =>
              rw [hs1'] at hsc1; simp at hsc1; obtain ⟨rfl, rfl⟩ := hsc1
              dsimp only
              cases hs2' : Dns.scanSection wire(msg.val) true false c2 tbl2 pos2 with
              | mk n2 r2 =>
                cases r2 with
                | mk x2 o2 =>
                  rw [hs2'] at hsc2; simp at hsc2; obtain ⟨rfl, rfl⟩ := hsc2
                  simp [han0, hns0]
        have hrecOpt_eq : Dns.recoveredOpt true wire(msg.val) =
            if (Dns.scanSection wire(msg.val) true true c3 tbl3 pos3.val).1 = 1 then
              Dns.recoverAdditionalOpt wire(msg.val) true c3 tbl3 pos3.val
            else none := by
          unfold Dns.recoveredOpt
          simp only [List.length_map, show ¬ msg.val.length < 12 by omega, ↓reduceIte,
            show Dns.be16 wire(msg.val) 4 = c0 from rfl, show Dns.be16 wire(msg.val) 6 = c1 from rfl,
            show Dns.be16 wire(msg.val) 8 = c2 from rfl, show Dns.be16 wire(msg.val) 10 = c3 from rfl,
            hdqS, han, hns, hoptScan_eq]
        have hdec_eq : Dns.decodeLenient wire(msg.val) =
            (match Dns.decodeRecords wire(msg.val) true c3 tbl3 pos3.val with
             | .error e => .error e
             | .ok (ar, p4, _) =>
               if Dns.optCount ar > 1 then .error .multipleOpt
               else if p4 ≠ msg.val.length then .error .trailingOctets
               else .ok { header := Dns.decodeHeader wire(msg.val), question := qs,
                          answer := an, authority := ns, additional := ar }) := by
          unfold Dns.decodeLenient Dns.decodeWith
          simp only [List.length_map, show ¬ msg.val.length < 12 by omega, ↓reduceIte,
            show Dns.be16 wire(msg.val) 4 = c0 from rfl, show Dns.be16 wire(msg.val) 6 = c1 from rfl,
            show Dns.be16 wire(msg.val) 8 = c2 from rfl, show Dns.be16 wire(msg.val) 10 = c3 from rfl,
            hdqS, han, hpan, hns, hpns, Bind.bind, Except.bind, pure, Except.pure,
            throw, throwThe, MonadExceptOf.throw]
          cases Dns.decodeRecords wire(msg.val) true c3 tbl3 pos3.val with
          | error _ => rfl
          | ok v => obtain ⟨ar, p4, _⟩ := v; rfl
        have hloop3 := records_loop msg hmax 3 (by decide) (le_refl _) c3 l3 pos3 m3 tbl3
          (.Header hdr :: (evsQ ++ evsAn ++ evsNs)) 0 0 c3 false hc3_lt (by decide) (by decide) hc3_lt
          rfl (fun _ => rfl) (fun _ => rfl) (fun h => by omega) hfuel3 (fun _ => hready3) hc3p
        cases har : Dns.decodeRecords wire(msg.val) true c3 tbl3 pos3.val with
        | error err3 =>
          rw [har] at hloop3
          obtain ⟨posF, pF, evsAr, errF, hfoldF, hoptF, hrecOpt3, hallRecAr⟩ := hloop3
          refine ⟨posF, pF, evsAr, some errF, ?_, hallRecAr, ?_, ?_, ?_⟩
          · simpa [List.append_assoc] using hfoldF
          · rw [hoptScan_eq]; simpa using hoptF
          · rw [hdec_eq, har]; left; rfl
          · intro o ho
            rw [hrecOpt_eq] at ho
            by_cases hsc1 : (Dns.scanSection wire(msg.val) true true c3 tbl3 pos3.val).1 = 1
            · rw [ite_eq_left hsc1] at ho
              refine ⟨?_, hrecOpt3 rfl rfl hsc1 o ho⟩
              simpa [hsc1] using hoptF
            · rw [ite_eq_right hsc1] at ho; cases ho
        | ok rar =>
          obtain ⟨ar, p4, tbl4⟩ := rar
          rw [har] at hloop3
          have hsc3 := scanSection_of_ok wire(msg.val) true true c3 tbl3 pos3.val ar p4 tbl4 har
          by_cases hmult : Dns.optCount ar > 1
          · simp only [show ¬ (3 < 3) by decide, false_and, false_or, Bool.false_eq_true, ↓reduceIte,
              Nat.zero_add, hmult] at hloop3
            obtain ⟨posF, pF, evsAr, errF, hfoldF, hoptT, hallRecAr⟩ := hloop3
            refine ⟨posF, pF, evsAr, some errF, ?_, hallRecAr, ?_, ?_, ?_⟩
            · simpa [List.append_assoc] using hfoldF
            · rw [hoptScan_eq, hsc3.1]; simpa [show Dns.optCount ar > 0 by omega] using hoptT
            · rw [hdec_eq, har]; simp [hmult]
            · intro o ho
              rw [hrecOpt_eq, hsc3.1] at ho
              simp [show Dns.optCount ar ≠ 1 by omega] at ho
          · simp only [show ¬ (3 < 3) by decide, false_and, false_or, Bool.false_eq_true, ↓reduceIte,
              Nat.zero_add, hmult, Bool.false_or] at hloop3
            obtain ⟨hp4_le, lRem, evsAr, posE, mE, hrmAr, hposE, hrecOpt3, hcases⟩ := hloop3
            rcases hcases with ⟨-, hfoldE, hoptE⟩ | ⟨himp, -⟩
            · refine ⟨posE, mE, evsAr, none, ?_, recordsMatch_all_rec msg .Additional evsAr ar hrmAr, ?_, ?_, ?_⟩
              · simpa [List.append_assoc] using hfoldE
              · rw [hoptScan_eq, hsc3.1]; exact hoptE
              · rw [hdec_eq, har]; simp only [hmult, ↓reduceIte]
                by_cases htr : p4 = msg.val.length
                · simp only [htr, ne_eq, not_true_eq_false, ↓reduceIte]
                  have hpan' : Dns.plainRRs (an.map .rr) = .ok an := by
                    rw [← plainRRs_map_rr anRaw an hpan]; exact hpan
                  have hpns' : Dns.plainRRs (ns.map .rr) = .ok ns := by
                    rw [← plainRRs_map_rr nsRaw ns hpns]; exact hpns
                  exact ⟨by simp, by rw [hposE, htr], hrmAn, hrmNs, hrmAr, hpan', hpns', by omega⟩
                · simp only [htr, ne_eq, not_false_eq_true, ↓reduceIte]
                  right; rw [hposE]; exact htr
              · intro o ho
                rw [hrecOpt_eq, hsc3.1] at ho
                by_cases h1 : Dns.optCount ar = 1
                · rw [ite_eq_left h1] at ho
                  exact ⟨by simpa [h1] using hoptE, hrecOpt3 (by simp) (by simp) o ho⟩
                · rw [ite_eq_right h1] at ho; cases ho
            · simp at himp
      -- Step 2 helper: run Authority + Additional (when `c2 > 0 ∨ c3 > 0`), given `an` already decoded & plain!
      have hrun_ns :
          ∀ (l2 : List Nat) (pos2 : Usize) (m2 : RM) (tbl2 : Dns.Table) (sec2 : Nat)
            (evsAn : List dns_message.Event) (an : List Dns.RR),
            c2 > 0 ∨ c3 > 0 → 2 ≤ sec2 → sec2 ≤ 3 →
            (c2 > 0 → sec2 = 2) → (c2 = 0 → c3 > 0 → sec2 = 3) →
            msg.val.length - pos2.val + 1 ≤ l2.length →
            (∀ e ∈ evsAn, match e with | .Record _ _ => True | _ => False) →
            RecordsMatch msg .Answer evsAn (an.map .rr) →
            (∃ anRaw, Dns.decodeRecords wire(msg.val) true c1 tblS posS.val = .ok (anRaw, pos2.val, tbl2) ∧
              Dns.plainRRs anRaw = .ok an) →
            Ready msg m2 tbl2 pos2 sec2 0 0 c2 c3 false →
            ∃ posF pF evs23 errOpt,
              List.foldlM (parseStep msg) (pos2, m2, .Header hdr :: (evsQ ++ evsAn), none, false) l2 =
                ok (posF, pF, .Header hdr :: (evsQ ++ evsAn ++ evs23), errOpt, true) ∧
              (∀ e ∈ evs23, match e with | .Record _ _ => True | _ => False) ∧
              dns_message.ReadMessage.opt_present pF =
                ok (decide ((Dns.optScan true wire(msg.val)).count > 0)) ∧
              (match Dns.decodeLenient wire(msg.val) with
               | .ok m =>
                 errOpt = none ∧ posF.val = msg.val.length ∧
                 ∃ evsNs evsAr,
                   evs23 = evsNs ++ evsAr ∧
                   RecordsMatch msg .Answer evsAn (m.answer.map .rr) ∧
                   RecordsMatch msg .Authority evsNs (m.authority.map .rr) ∧
                   RecordsMatch msg .Additional evsAr m.additional ∧
                   Dns.plainRRs (m.answer.map .rr) = .ok m.answer ∧
                   Dns.plainRRs (m.authority.map .rr) = .ok m.authority ∧
                   Dns.optCount m.additional ≤ 1
               | .error _ => errOpt.isSome = true ∨ posF.val ≠ msg.val.length) ∧
              (∀ o, Dns.recoveredOpt true wire(msg.val) = some o →
                dns_message.ReadMessage.opt_present pF = ok true ∧
                FirstOptRec msg evs23 o) := by
        intro l2 pos2 m2 tbl2 sec2 evsAn an hpos23 hs2a hs2b hc2s hc3s hfuel2 hrecAn hrmAn hprevAn hready2
        obtain ⟨anRaw, han, hpan⟩ := hprevAn
        have han0 : Dns.optCount anRaw = 0 := (plainRRs_ok_iff anRaw).mp ⟨an, hpan⟩
        have hsc1 := scanSection_of_ok wire(msg.val) true false c1 tblS posS.val anRaw pos2.val tbl2 han
        by_cases hc20 : c2 = 0
        · have hc3p : c3 > 0 := by omega
          have hsec3 : sec2 = 3 := hc3s hc20 hc3p
          subst hsec3
          have hready3 : Ready msg m2 tbl2 pos2 3 0 0 0 c3 false := by simpa [hc20] using hready2
          obtain ⟨posF, pF, evsAr, errOpt, hfold, hallAr, hopt, hdec, hrec⟩ :=
            hrun_add l2 pos2 m2 tbl2 evsAn [] an [] hc3p hfuel2 hrecAn (fun _ h => by cases h) hrmAn trivial
              ⟨anRaw, pos2.val, tbl2, han, hpan, [], by simp [hc20, Dns.decodeRecords, pure, Except.pure], rfl⟩ hready3
          refine ⟨posF, pF, evsAr, errOpt, by simpa using hfold, hallAr, hopt, ?_, hrec⟩
          cases hd : Dns.decodeLenient wire(msg.val) with
          | error _ => rw [hd] at hdec; exact hdec
          | ok m =>
            rw [hd] at hdec
            obtain ⟨he, hp, h1, h2, h3, h4, h5, h6⟩ := hdec
            exact ⟨he, hp, [], evsAr, rfl, h1, h2, h3, h4, h5, h6⟩
        · have hc2p : c2 > 0 := by omega
          have hsec2 : sec2 = 2 := hc2s hc2p
          subst hsec2
          have hloop2 := records_loop msg hmax 2 (by decide) (by decide) c2 l2 pos2 m2 tbl2
            (.Header hdr :: (evsQ ++ evsAn)) 0 c2 c3 false hc2_lt (by decide) hc2_lt hc3_lt
            rfl (fun _ => rfl) (fun h => by omega) (fun _ => rfl) hfuel2 (fun _ => hready2) hc2p
          cases hns : Dns.decodeRecords wire(msg.val) true c2 tbl2 pos2.val with
          | error err2 =>
            rw [hns] at hloop2
            obtain ⟨posF, pF, evsNs, errF, hfoldF, hoptF, -, hallRecNs⟩ := hloop2
            have hsc2e := scanSection_of_error wire(msg.val) true false c2 tbl2 pos2.val err2 hns
            refine ⟨posF, pF, evsNs, some errF, by simpa [List.append_assoc] using hfoldF, hallRecNs, ?_, ?_, ?_⟩
            · unfold Dns.optScan
              simp only [List.length_map, show ¬ msg.val.length < 12 by omega, ↓reduceIte,
                show Dns.be16 wire(msg.val) 4 = c0 from rfl, show Dns.be16 wire(msg.val) 6 = c1 from rfl,
                show Dns.be16 wire(msg.val) 8 = c2 from rfl, show Dns.be16 wire(msg.val) 10 = c3 from rfl, hdqS]
              cases hs1' : Dns.scanSection wire(msg.val) true false c1 tblS posS.val with
              | mk n1 r1 =>
                cases r1 with
                | mk x1 o1 =>
                  rw [hs1'] at hsc1; simp at hsc1; obtain ⟨rfl, rfl⟩ := hsc1
                  cases hs2' : Dns.scanSection wire(msg.val) true false c2 tbl2 pos2.val with
                  | mk n2 r2 =>
                    cases r2 with
                    | mk x2 o2 =>
                      rw [hs2'] at hsc2e; simp at hsc2e; subst hsc2e
                      simpa [han0, hs2'] using hoptF
            · unfold Dns.decodeLenient Dns.decodeWith
              simp only [List.length_map, show ¬ msg.val.length < 12 by omega, ↓reduceIte,
                show Dns.be16 wire(msg.val) 4 = c0 from rfl, show Dns.be16 wire(msg.val) 6 = c1 from rfl,
                show Dns.be16 wire(msg.val) 8 = c2 from rfl, show Dns.be16 wire(msg.val) 10 = c3 from rfl,
                hdqS, han, hpan, hns, Bind.bind, Except.bind]
              left; rfl
            · intro o ho
              unfold Dns.recoveredOpt at ho
              simp only [List.length_map, show ¬ msg.val.length < 12 by omega, ↓reduceIte,
                show Dns.be16 wire(msg.val) 4 = c0 from rfl, show Dns.be16 wire(msg.val) 6 = c1 from rfl,
                show Dns.be16 wire(msg.val) 8 = c2 from rfl, show Dns.be16 wire(msg.val) 10 = c3 from rfl,
                hdqS, han, hns] at ho
              cases ho
          | ok rns =>
            obtain ⟨nsRaw, p3, tbl3⟩ := rns
            rw [hns] at hloop2
            have hsc2 := scanSection_of_ok wire(msg.val) true false c2 tbl2 pos2.val nsRaw p3 tbl3 hns
            by_cases hopt2 : Dns.optCount nsRaw > 0
            · simp only [show (2 : Nat) < 3 by decide, true_and, hopt2, true_or, ↓reduceIte] at hloop2
              obtain ⟨posF, pF, evsNs, errF, hfoldF, hoptT, hallRecNs⟩ := hloop2
              have hpns_err : ∃ err, Dns.plainRRs nsRaw = .error err := by
                cases hp : Dns.plainRRs nsRaw with
                | error e => exact ⟨e, rfl⟩
                | ok ps =>
                  have := (plainRRs_ok_iff nsRaw).mp ⟨ps, hp⟩; omega
              have hoptScan_pos : (Dns.optScan true wire(msg.val)).count > 0 := by
                unfold Dns.optScan
                simp only [List.length_map, show ¬ msg.val.length < 12 by omega, ↓reduceIte,
                  show Dns.be16 wire(msg.val) 4 = c0 from rfl, show Dns.be16 wire(msg.val) 6 = c1 from rfl,
                  show Dns.be16 wire(msg.val) 8 = c2 from rfl, show Dns.be16 wire(msg.val) 10 = c3 from rfl, hdqS]
                cases hs1' : Dns.scanSection wire(msg.val) true false c1 tblS posS.val with
                | mk n1 r1 =>
                  cases r1 with
                  | mk x1 o1 =>
                    rw [hs1'] at hsc1; simp at hsc1; obtain ⟨rfl, rfl⟩ := hsc1
                    dsimp only
                    cases hs2' : Dns.scanSection wire(msg.val) true false c2 tbl2 pos2.val with
                    | mk n2 r2 =>
                      cases r2 with
                      | mk x2 o2 =>
                        rw [hs2'] at hsc2; simp at hsc2; obtain ⟨rfl, rfl⟩ := hsc2
                        dsimp only
                        cases Dns.scanSection wire(msg.val) true true c3 tbl3 p3 with
                        | mk n3 r3 => cases r3; simp; omega
              refine ⟨posF, pF, evsNs, some errF, by simpa [List.append_assoc] using hfoldF, hallRecNs,
                by simpa [hoptScan_pos] using hoptT, ?_, ?_⟩
              · obtain ⟨e, he⟩ := hpns_err
                unfold Dns.decodeLenient Dns.decodeWith
                simp only [List.length_map, show ¬ msg.val.length < 12 by omega, ↓reduceIte,
                  show Dns.be16 wire(msg.val) 4 = c0 from rfl, show Dns.be16 wire(msg.val) 6 = c1 from rfl,
                  show Dns.be16 wire(msg.val) 8 = c2 from rfl, show Dns.be16 wire(msg.val) 10 = c3 from rfl,
                  hdqS, han, hpan, hns, he, Bind.bind, Except.bind]
                left; rfl
              · intro o ho
                unfold Dns.recoveredOpt at ho
                simp only [List.length_map, show ¬ msg.val.length < 12 by omega, ↓reduceIte,
                  show Dns.be16 wire(msg.val) 4 = c0 from rfl, show Dns.be16 wire(msg.val) 6 = c1 from rfl,
                  show Dns.be16 wire(msg.val) 8 = c2 from rfl, show Dns.be16 wire(msg.val) 10 = c3 from rfl,
                  hdqS, han, hns] at ho
                by_cases hcnt1 : (Dns.optScan true wire(msg.val)).count = 1
                · rw [ite_eq_left hcnt1] at ho
                  have hsc3_0 : (Dns.scanSection wire(msg.val) true true c3 tbl3 p3).1 = 0 := by
                    have hos := optScan_of_sections wire(msg.val) (by simp; omega) qs posS.val tblS hdqS anRaw pos2.val tbl2 han nsRaw p3 tbl3 hns
                    rw [hos] at hcnt1; dsimp only [c3]; omega
                  rw [recoverAdditionalOpt_none_of_scan0 wire(msg.val) true true c3 tbl3 p3 hsc3_0] at ho
                  cases ho
                · rw [ite_eq_right hcnt1] at ho; cases ho
            · have hns0 : Dns.optCount nsRaw = 0 := by omega
              obtain ⟨ns, hpns⟩ := (plainRRs_ok_iff nsRaw).mpr hns0
              have hns_map : nsRaw = ns.map .rr := plainRRs_map_rr nsRaw ns hpns
              simp only [show (2 : Nat) < 3 by decide, true_and, hopt2, false_or, show (2 : Nat) ≠ 3 by decide,
                false_and, ↓reduceIte, Bool.false_or, decide_false] at hloop2
              obtain ⟨hp3_le, lRem, evsNs, posE, mE, hrmNs, hposE, -, hcases⟩ := hloop2
              have hrmNs' : RecordsMatch msg .Authority evsNs (ns.map .rr) := by
                simpa [DnsRData.secOf, hns_map] using hrmNs
              have hallRecNs := recordsMatch_all_rec msg .Authority evsNs (ns.map .rr) hrmNs'
              rcases hcases with ⟨hdone2, hfoldE, hoptE⟩ | ⟨hmore2, hfuel3, hfoldE, secNext, hgt2, hle3, -, -, h23, hready3⟩
              · have hc30 : c3 = 0 := by simp at hdone2; exact hdone2
                refine ⟨posE, mE, evsNs, none, by simpa [List.append_assoc] using hfoldE, hallRecNs, ?_, ?_, ?_⟩
                · have hos := optScan_of_sections wire(msg.val) (by simp; omega) qs posS.val tblS hdqS anRaw pos2.val tbl2 han nsRaw p3 tbl3 hns
                  rw [hos]; simpa [han0, hns0, show Dns.be16 wire(msg.val) 10 = 0 from hc30, Dns.scanSection] using hoptE
                · unfold Dns.decodeLenient Dns.decodeWith
                  simp only [List.length_map, show ¬ msg.val.length < 12 by omega, ↓reduceIte,
                    show Dns.be16 wire(msg.val) 4 = c0 from rfl, show Dns.be16 wire(msg.val) 6 = c1 from rfl,
                    show Dns.be16 wire(msg.val) 8 = c2 from rfl, show Dns.be16 wire(msg.val) 10 = c3 from rfl,
                    hdqS, han, hpan, hns, hpns, hc30, Dns.decodeRecords, Dns.optCount, List.filter_nil,
                    List.length_nil, show ¬ (0 > 1) by decide, Bind.bind, Except.bind, pure, Except.pure,
                    throw, throwThe, MonadExceptOf.throw]
                  by_cases htr : p3 = msg.val.length
                  · simp only [htr, ne_eq, not_true_eq_false, ↓reduceIte]
                    have hpan' : Dns.plainRRs (an.map .rr) = .ok an := by rw [← plainRRs_map_rr anRaw an hpan]; exact hpan
                    have hpns' : Dns.plainRRs (ns.map .rr) = .ok ns := by rw [← hns_map]; exact hpns
                    exact ⟨by simp, by rw [hposE, htr], evsNs, [], by simp, hrmAn, hrmNs', trivial, hpan', hpns', by decide⟩
                  · simp only [htr, ne_eq, not_false_eq_true, ↓reduceIte]
                    right; rw [hposE]; exact htr
                · intro o ho
                  unfold Dns.recoveredOpt at ho
                  simp only [List.length_map, show ¬ msg.val.length < 12 by omega, ↓reduceIte,
                    show Dns.be16 wire(msg.val) 4 = c0 from rfl, show Dns.be16 wire(msg.val) 6 = c1 from rfl,
                    show Dns.be16 wire(msg.val) 8 = c2 from rfl, show Dns.be16 wire(msg.val) 10 = c3 from rfl,
                    hdqS, han, hns, hc30, Dns.recoverAdditionalOpt] at ho
                  simp at ho
              · have hc3p : c3 > 0 := by omega
                have hsec3 : secNext = 3 := h23 (by simp) hc3p
                subst hsec3
                have hready3' : Ready msg mE tbl3 posE 3 0 0 0 c3 false := by simpa using hready3
                obtain ⟨posF, pF, evsAr, errOpt, hfold3, hallAr, hopt3, hdec3, hrec3⟩ :=
                  hrun_add lRem posE mE tbl3 evsAn evsNs an ns hc3p (by rw [hposE]; exact hfuel3)
                    hrecAn hallRecNs hrmAn hrmNs' ⟨anRaw, pos2.val, tbl2, han, hpan, nsRaw, by rw [hposE]; exact hns, hpns⟩ hready3'
                refine ⟨posF, pF, evsNs ++ evsAr, errOpt, ?_, ?_, hopt3, ?_, ?_⟩
                · rw [hfoldE]; simpa [List.append_assoc] using hfold3
                · intro e he
                  rcases List.mem_append.mp he with h | h
                  · exact hallRecNs e h
                  · exact hallAr e h
                · cases hd : Dns.decodeLenient wire(msg.val) with
                  | error _ => rw [hd] at hdec3; exact hdec3
                  | ok m =>
                    rw [hd] at hdec3
                    obtain ⟨he, hp, h1, h2, h3, h4, h5, h6⟩ := hdec3
                    exact ⟨he, hp, evsNs, evsAr, rfl, h1, h2, h3, h4, h5, h6⟩
                · intro o ho
                  obtain ⟨hoptT, hfirst⟩ := hrec3 o ho
                  exact ⟨hoptT, firstOptRec_append msg evsNs evsAr o
                    (recordsMatch_notAdditionalOpt msg .Authority (by intro h; cases h) evsNs _ hrmNs') hfirst⟩
      -- Step 1: run Answer (or skip straight to `hrun_ns` when `c1 = 0`)!
      by_cases hc10 : c1 = 0
      · have hpos23 : c2 > 0 ∨ c3 > 0 := by omega
        have hs2a : 2 ≤ secS := by
          by_cases hc2p : c2 > 0
          · rw [h2S hc10 hc2p]
          · rw [h3S hc10 (by omega) (by omega)]; decide
        have hready2 : Ready msg mS tblS posS secS 0 0 c2 c3 false := by simpa [hc10] using hreadyS
        obtain ⟨posF, pF, evs23, errOpt, hfold, hall23, hopt, hdec, hrec⟩ :=
          hrun_ns lS posS mS tblS secS [] [] hpos23 hs2a hs3S (h2S hc10) (h3S hc10) hfuelS
            (fun _ h => by cases h) trivial
            ⟨[], by simp [hc10, Dns.decodeRecords, pure, Except.pure], rfl⟩ hready2
        refine ⟨posF, pF, evs23, errOpt, by simpa using hfold, hall23, hopt, ?_, hrec⟩
        cases hd : Dns.decodeLenient wire(msg.val) with
        | error _ => rw [hd] at hdec; exact hdec
        | ok m =>
          rw [hd] at hdec
          obtain ⟨he, hp, evsNs, evsAr, hevs, h1, h2, h3, h4, h5, h6⟩ := hdec
          exact ⟨he, hp, [], evsNs, evsAr, by simpa using hevs, h1, h2, h3, h4, h5, h6⟩
      · have hc1p : c1 > 0 := by omega
        have hsec1 : secS = 1 := h1S hc1p
        subst hsec1
        have hloop1 := records_loop msg hmax 1 (le_refl _) (by decide) c1 lS posS mS tblS
          (.Header hdr :: evsQ) c1 c2 c3 false hc1_lt hc1_lt hc2_lt hc3_lt
          rfl (fun h => by omega) (fun h => by omega) (fun _ => rfl) hfuelS (fun _ => hreadyS) hc1p
        cases han : Dns.decodeRecords wire(msg.val) true c1 tblS posS.val with
        | error err1 =>
          rw [han] at hloop1
          obtain ⟨posF, pF, evsAn, errF, hfoldF, hoptF, -, hallRecAn⟩ := hloop1
          have hsc1e := scanSection_of_error wire(msg.val) true false c1 tblS posS.val err1 han
          refine ⟨posF, pF, evsAn, some errF, by simpa [List.append_assoc] using hfoldF, hallRecAn, ?_, ?_, ?_⟩
          · unfold Dns.optScan
            simp only [List.length_map, show ¬ msg.val.length < 12 by omega, ↓reduceIte,
              show Dns.be16 wire(msg.val) 4 = c0 from rfl, show Dns.be16 wire(msg.val) 6 = c1 from rfl,
              show Dns.be16 wire(msg.val) 8 = c2 from rfl, show Dns.be16 wire(msg.val) 10 = c3 from rfl, hdqS]
            cases hs1' : Dns.scanSection wire(msg.val) true false c1 tblS posS.val with
            | mk n1 r1 =>
              cases r1 with
              | mk x1 o1 =>
                rw [hs1'] at hsc1e; simp at hsc1e; subst hsc1e
                simpa [hs1'] using hoptF
          · unfold Dns.decodeLenient Dns.decodeWith
            simp only [List.length_map, show ¬ msg.val.length < 12 by omega, ↓reduceIte,
              show Dns.be16 wire(msg.val) 4 = c0 from rfl, show Dns.be16 wire(msg.val) 6 = c1 from rfl,
              show Dns.be16 wire(msg.val) 8 = c2 from rfl, show Dns.be16 wire(msg.val) 10 = c3 from rfl,
              hdqS, han, Bind.bind, Except.bind]
            left; rfl
          · intro o ho
            unfold Dns.recoveredOpt at ho
            simp only [List.length_map, show ¬ msg.val.length < 12 by omega, ↓reduceIte,
              show Dns.be16 wire(msg.val) 4 = c0 from rfl, show Dns.be16 wire(msg.val) 6 = c1 from rfl,
              show Dns.be16 wire(msg.val) 8 = c2 from rfl, show Dns.be16 wire(msg.val) 10 = c3 from rfl,
              hdqS, han] at ho
            cases ho
        | ok ran =>
          obtain ⟨anRaw, p2, tbl2⟩ := ran
          rw [han] at hloop1
          have hsc1 := scanSection_of_ok wire(msg.val) true false c1 tblS posS.val anRaw p2 tbl2 han
          by_cases hopt1 : Dns.optCount anRaw > 0
          · simp only [show (1 : Nat) < 3 by decide, true_and, hopt1, true_or, ↓reduceIte] at hloop1
            obtain ⟨posF, pF, evsAn, errF, hfoldF, hoptT, hallRecAn⟩ := hloop1
            have hpan_err : ∃ err, Dns.plainRRs anRaw = .error err := by
              cases hp : Dns.plainRRs anRaw with
              | error e => exact ⟨e, rfl⟩
              | ok ps =>
                have := (plainRRs_ok_iff anRaw).mp ⟨ps, hp⟩; omega
            have hoptScan_pos : (Dns.optScan true wire(msg.val)).count > 0 := by
              unfold Dns.optScan
              simp only [List.length_map, show ¬ msg.val.length < 12 by omega, ↓reduceIte,
                show Dns.be16 wire(msg.val) 4 = c0 from rfl, show Dns.be16 wire(msg.val) 6 = c1 from rfl,
                show Dns.be16 wire(msg.val) 8 = c2 from rfl, show Dns.be16 wire(msg.val) 10 = c3 from rfl, hdqS]
              cases hs1' : Dns.scanSection wire(msg.val) true false c1 tblS posS.val with
              | mk n1 r1 =>
                cases r1 with
                | mk x1 o1 =>
                  rw [hs1'] at hsc1; simp at hsc1; obtain ⟨rfl, rfl⟩ := hsc1
                  dsimp only
                  cases Dns.scanSection wire(msg.val) true false c2 tbl2 p2 with
                  | mk n2 r2 =>
                    cases r2 with
                    | mk x2 o2 =>
                      cases o2 with
                      | none => simp; omega
                      | some pt =>
                        dsimp only
                        cases Dns.scanSection wire(msg.val) true true c3 pt.2 pt.1 with
                        | mk n3 r3 => cases r3; simp; omega
            refine ⟨posF, pF, evsAn, some errF, by simpa [List.append_assoc] using hfoldF, hallRecAn,
              by simpa [hoptScan_pos] using hoptT, ?_, ?_⟩
            · obtain ⟨e, he⟩ := hpan_err
              unfold Dns.decodeLenient Dns.decodeWith
              simp only [List.length_map, show ¬ msg.val.length < 12 by omega, ↓reduceIte,
                show Dns.be16 wire(msg.val) 4 = c0 from rfl, show Dns.be16 wire(msg.val) 6 = c1 from rfl,
                show Dns.be16 wire(msg.val) 8 = c2 from rfl, show Dns.be16 wire(msg.val) 10 = c3 from rfl,
                hdqS, han, he, Bind.bind, Except.bind]
              left; rfl
            · intro o ho
              unfold Dns.recoveredOpt at ho
              simp only [List.length_map, show ¬ msg.val.length < 12 by omega, ↓reduceIte,
                show Dns.be16 wire(msg.val) 4 = c0 from rfl, show Dns.be16 wire(msg.val) 6 = c1 from rfl,
                show Dns.be16 wire(msg.val) 8 = c2 from rfl, show Dns.be16 wire(msg.val) 10 = c3 from rfl,
                hdqS, han] at ho
              cases hns : Dns.decodeRecords wire(msg.val) true c2 tbl2 p2 with
              | error _ => rw [hns] at ho; cases ho
              | ok rns =>
                obtain ⟨nsRaw, p3, tbl3⟩ := rns
                rw [hns] at ho; dsimp only at ho
                by_cases hcnt1 : (Dns.optScan true wire(msg.val)).count = 1
                · rw [ite_eq_left hcnt1] at ho
                  have hsc3_0 : (Dns.scanSection wire(msg.val) true true c3 tbl3 p3).1 = 0 := by
                    have hos := optScan_of_sections wire(msg.val) (by simp; omega) qs posS.val tblS hdqS anRaw p2 tbl2 han nsRaw p3 tbl3 hns
                    rw [hos] at hcnt1; dsimp only [c3]; omega
                  rw [recoverAdditionalOpt_none_of_scan0 wire(msg.val) true true c3 tbl3 p3 hsc3_0] at ho
                  cases ho
                · rw [ite_eq_right hcnt1] at ho; cases ho
          · have han0 : Dns.optCount anRaw = 0 := by omega
            obtain ⟨an, hpan⟩ := (plainRRs_ok_iff anRaw).mpr han0
            have han_map : anRaw = an.map .rr := plainRRs_map_rr anRaw an hpan
            simp only [show (1 : Nat) < 3 by decide, true_and, hopt1, false_or, show (1 : Nat) ≠ 3 by decide,
              false_and, ↓reduceIte, Bool.false_or, decide_false] at hloop1
            obtain ⟨hp2_le, lRem, evsAn, posE, mE, hrmAn, hposE, -, hcases⟩ := hloop1
            have hrmAn' : RecordsMatch msg .Answer evsAn (an.map .rr) := by
              simpa [DnsRData.secOf, han_map] using hrmAn
            have hallRecAn := recordsMatch_all_rec msg .Answer evsAn (an.map .rr) hrmAn'
            rcases hcases with ⟨hdone1, hfoldE, hoptE⟩ | ⟨hmore1, hfuel2, hfoldE, secNext, hgt1, hle3, h12, h13, -, hready2⟩
            · have ⟨hc20, hc30⟩ : c2 = 0 ∧ c3 = 0 := by simp at hdone1; exact hdone1
              refine ⟨posE, mE, evsAn, none, by simpa [List.append_assoc] using hfoldE, hallRecAn, ?_, ?_, ?_⟩
              · have hos := optScan_of_sections wire(msg.val) (by simp; omega) qs posS.val tblS hdqS anRaw p2 tbl2 han [] p2 tbl2
                  (by simp [show Dns.be16 wire(msg.val) 8 = 0 from hc20, Dns.decodeRecords, pure, Except.pure])
                rw [hos, han0]
                simpa [show Dns.be16 wire(msg.val) 10 = 0 from hc30, Dns.optCount, Dns.scanSection] using hoptE
              · unfold Dns.decodeLenient Dns.decodeWith
                simp only [List.length_map, show ¬ msg.val.length < 12 by omega, ↓reduceIte,
                  show Dns.be16 wire(msg.val) 4 = c0 from rfl, show Dns.be16 wire(msg.val) 6 = c1 from rfl,
                  show Dns.be16 wire(msg.val) 8 = c2 from rfl, show Dns.be16 wire(msg.val) 10 = c3 from rfl,
                  hdqS, han, hpan, hc20, hc30, Dns.decodeRecords, Dns.plainRRs, Dns.optCount, List.filter_nil,
                  List.length_nil, show ¬ (0 > 1) by decide, Bind.bind, Except.bind, pure, Except.pure,
                  throw, throwThe, MonadExceptOf.throw]
                by_cases htr : p2 = msg.val.length
                · simp only [htr, ne_eq, not_true_eq_false, ↓reduceIte]
                  have hpan' : Dns.plainRRs (an.map .rr) = .ok an := by rw [← han_map]; exact hpan
                  exact ⟨by simp, by rw [hposE, htr], evsAn, [], [], by simp, hrmAn', trivial, trivial, hpan', rfl, by decide⟩
                · simp only [htr, ne_eq, not_false_eq_true, ↓reduceIte]
                  right; rw [hposE]; exact htr
              · intro o ho
                unfold Dns.recoveredOpt at ho
                simp only [List.length_map, show ¬ msg.val.length < 12 by omega, ↓reduceIte,
                  show Dns.be16 wire(msg.val) 4 = c0 from rfl, show Dns.be16 wire(msg.val) 6 = c1 from rfl,
                  show Dns.be16 wire(msg.val) 8 = c2 from rfl, show Dns.be16 wire(msg.val) 10 = c3 from rfl,
                  hdqS, han, hc20, hc30, Dns.decodeRecords, Dns.recoverAdditionalOpt, pure, Except.pure] at ho
                simp at ho
            · have hpos23 : c2 > 0 ∨ c3 > 0 := by omega
              have hready2' : Ready msg mE tbl2 posE secNext 0 0 c2 c3 false := by simpa using hready2
              obtain ⟨posF, pF, evs23, errOpt, hfold2, hall23, hopt2, hdec2, hrec2⟩ :=
                hrun_ns lRem posE mE tbl2 secNext evsAn an hpos23 (by omega) hle3 (h12 (by simp)) (h13 (by simp))
                  (by rw [hposE]; exact hfuel2) hallRecAn hrmAn' ⟨anRaw, by rw [hposE]; exact han, hpan⟩ hready2'
              refine ⟨posF, pF, evsAn ++ evs23, errOpt, ?_, ?_, hopt2, ?_, ?_⟩
              · rw [hfoldE]; simpa [List.append_assoc] using hfold2
              · intro e he
                rcases List.mem_append.mp he with h | h
                · exact hallRecAn e h
                · exact hall23 e h
              · cases hd : Dns.decodeLenient wire(msg.val) with
                | error _ => rw [hd] at hdec2; exact hdec2
                | ok m =>
                  rw [hd] at hdec2
                  obtain ⟨he, hp, evsNs, evsAr, hevs, h1, h2, h3, h4, h5, h6⟩ := hdec2
                  exact ⟨he, hp, evsAn, evsNs, evsAr, by rw [hevs, List.append_assoc], h1, h2, h3, h4, h5, h6⟩
              · intro o ho
                obtain ⟨hoptT, hfirst⟩ := hrec2 o ho
                exact ⟨hoptT, firstOptRec_append msg evsAn evs23 o
                  (recordsMatch_notAdditionalOpt msg .Answer (by intro h; cases h) evsAn _ hrmAn') hfirst⟩
    -- Dispatch Question section (`c0 = 0` vs `c0 > 0`)!
    by_cases hc00 : c0 = 0
    · have hposR : c1 > 0 ∨ c2 > 0 ∨ c3 > 0 := by omega
      have hsec_pos : 1 ≤ p1.section.val := by
        by_contra h0
        have hs0' : p1.section.val = 0 := by omega
        have hnz := hnz_sec
        rw [hcs1_eq, hs0'] at hnz; simp [hc00, mkU16_val 0 (by decide)] at hnz
      have hsec_le3 : p1.section.val ≤ 3 := by rw [hsec1]; omega
      have h1S : c1 > 0 → p1.section.val = 1 := by
        intro hc1p; by_contra hne1
        have h0 := hallz 1 (by omega) (by rw [← hs'_adv, ← hsec1]; omega)
        rw [hc_val_eq] at h0; have := congrArg UScalar.val h0; simp [mkU16_val c1 hc1_lt] at this; omega
      have h2S : c1 = 0 → c2 > 0 → p1.section.val = 2 := by
        intro hc10 hc2p
        have hne1 : p1.section.val ≠ 1 := by
          intro h1; have hnz := hnz_sec
          rw [hcs1_eq, h1] at hnz; simp [hc10, mkU16_val 0 (by decide)] at hnz
        by_contra hne2
        have h0 := hallz 2 (by omega) (by rw [← hs'_adv, ← hsec1]; omega)
        rw [hc_val_eq] at h0; have := congrArg UScalar.val h0; simp [mkU16_val c2 hc2_lt] at this; omega
      have h3S : c1 = 0 → c2 = 0 → c3 > 0 → p1.section.val = 3 := by
        intro hc10 hc20 _
        have hne1 : p1.section.val ≠ 1 := by
          intro h1; have hnz := hnz_sec
          rw [hcs1_eq, h1] at hnz; simp [hc10, mkU16_val 0 (by decide)] at hnz
        have hne2 : p1.section.val ≠ 2 := by
          intro h2; have hnz := hnz_sec
          rw [hcs1_eq, h2] at hnz; simp [hc20, mkU16_val 0 (by decide)] at hnz
        omega
      have hready0 : Ready msg { p1 with out := none } [] 12#usize p1.section.val 0 c1 c2 c3 false := by
        simpa [hc00] using hreadyH
      obtain ⟨posF, pF, evsR, errOpt, hfoldR, hallR, hoptR, hdecR, hrecR⟩ :=
        hrun_sections xsH 12#usize { p1 with out := none } [] [] [] p1.section.val hposR hsec_pos hsec_le3
          h1S h2S h3S (by rw [hlenH]; omega) (by simp [hc00, Dns.decodeQuestions, pure, Except.pure])
          rfl trivial hready0
      refine ⟨p0, posF, pF, .Header hdr :: evsR, errOpt, hp0,
        by rw [hrgH, fold_step_cons msg xH xsH _ _ hstepH]; simpa using hfoldR, hoptR, ?_, ?_, ?_⟩
      · cases hd : Dns.decodeLenient wire(msg.val) with
        | error _ =>
          rw [hd] at hdecR
          rcases hdecR with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
        | ok m =>
          rw [hd] at hdecR
          obtain ⟨he, hp, evsAn, evsNs, evsAr, hevs, h1, h2, h3, h4, h5, h6⟩ := hdecR
          have hm_q : m.question = [] ∧ Dns.decodeHeader wire(msg.val) = m.header := by
            unfold Dns.decodeLenient Dns.decodeWith at hd
            simp only [List.length_map, show ¬ msg.val.length < 12 by omega, ↓reduceIte,
              show Dns.be16 wire(msg.val) 4 = c0 from rfl, hc00, Dns.decodeQuestions,
              Bind.bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hd
            cases han : Dns.decodeRecords wire(msg.val) true (Dns.be16 wire(msg.val) 6) [] 12 <;>
              rw [han] at hd <;> simp at hd
            cases hpan : Dns.plainRRs _ <;> rw [hpan] at hd <;> simp at hd
            cases hns : Dns.decodeRecords wire(msg.val) true (Dns.be16 wire(msg.val) 8) _ _ <;>
              rw [hns] at hd <;> simp at hd
            cases hpns : Dns.plainRRs _ <;> rw [hpns] at hd <;> simp at hd
            cases har : Dns.decodeRecords wire(msg.val) true (Dns.be16 wire(msg.val) 10) _ _ with
            | error _ => rw [har] at hd; simp at hd
            | ok ar =>
              rw [har] at hd; simp at hd
              by_cases hoc : 1 < Dns.optCount ar.1
              · rw [ite_eq_left hoc] at hd; cases hd
              rw [ite_eq_right hoc] at hd
              by_cases htr : ar.2.1 = msg.val.length
              · rw [ite_eq_left htr] at hd; simp only [Except.ok.injEq] at hd; cases hd; exact ⟨rfl, rfl⟩
              rw [ite_eq_right htr] at hd; cases hd
          exact ⟨he, hp, hdr, [], evsAn, evsNs, evsAr, by simpa using hevs, hm_q.2,
            by rw [hm_q.1]; trivial, (fun _ _ h => by cases h), h1, h2, h3, h4, h5, h6⟩
      · intro _
        simp only [Dns.receivedQuestions, show Dns.be16 wire(msg.val) 4 = c0 from rfl, hc00,
          Dns.decodeQuestions, pure, Except.pure]
        exact ⟨hdr, [], evsR, rfl, rfl, trivial, (fun _ _ h => by cases h), hallR⟩
      · intro o ho
        obtain ⟨hoptT, hfirst⟩ := hrecR o ho
        exact ⟨hoptT, firstOptRec_cons msg _ evsR o trivial hfirst⟩
    · have hc0p : c0 > 0 := by omega
      have hsec0 : p1.section.val = 0 := by
        by_contra hne0
        have h0 := hallz 0 (le_refl _) (by rw [← hs'_adv, ← hsec1]; omega)
        rw [hc_val_eq] at h0; have := congrArg UScalar.val h0; simp [mkU16_val c0 hc0_lt] at this; omega
      have hready0 : Ready msg { p1 with out := none } [] 12#usize 0 c0 c1 c2 c3 false := by
        simpa [hsec0] using hreadyH
      have hqloop := questions_loop msg hmax c0 xsH 12#usize { p1 with out := none } [] [.Header hdr]
        c1 c2 c3 hc0_lt hc1_lt hc2_lt hc3_lt (by rw [hlenH]; omega) (fun _ => hready0)
      cases hdq : Dns.decodeQuestions wire(msg.val) c0 [] 12 with
      | error errQ =>
        rw [show (12#usize : Usize).val = 12 from rfl, hdq] at hqloop
        obtain ⟨posF, pF, evsF, errF, hfoldF, hoptF, hallQ, hlenF⟩ := hqloop hc0p
        refine ⟨p0, posF, pF, .Header hdr :: evsF, some errF, hp0,
          by rw [hrgH, fold_step_cons msg xH xsH _ _ hstepH]; simpa using hfoldF, ?_, ?_, ?_, ?_⟩
        · unfold Dns.optScan
          simp only [List.length_map, show ¬ msg.val.length < 12 by omega, ↓reduceIte,
            show Dns.be16 wire(msg.val) 4 = c0 from rfl, hdq]
          simpa using hoptF
        · unfold Dns.decodeLenient Dns.decodeWith
          simp only [List.length_map, show ¬ msg.val.length < 12 by omega, ↓reduceIte,
            show Dns.be16 wire(msg.val) 4 = c0 from rfl, hdq, Bind.bind, Except.bind]
          left; rfl
        · intro _
          simp only [Dns.receivedQuestions, show Dns.be16 wire(msg.val) 4 = c0 from rfl, hdq]
          refine ⟨rfl, fun e he => ?_, hdr, evsF, rfl, hlenF⟩
          rcases List.mem_cons.mp he with rfl | hm
          · trivial
          · have hq := hallQ e hm; cases e <;> simp at hq ⊢
        · intro o ho
          unfold Dns.recoveredOpt at ho
          simp only [List.length_map, show ¬ msg.val.length < 12 by omega, ↓reduceIte,
            show Dns.be16 wire(msg.val) 4 = c0 from rfl, hdq] at ho
          cases ho
      | ok rq =>
        obtain ⟨qs, eQ, tblQ⟩ := rq
        rw [show (12#usize : Usize).val = 12 from rfl, hdq] at hqloop
        obtain ⟨heQ_ge, heQ_le, lRem, evsQ, posE, mE, hlenQ, hqm, hhead, hposE, hcases⟩ := hqloop.2 hc0p
        rcases hcases with ⟨hc10, hc20, hc30, hfoldE, hoptE⟩ | ⟨hposR, hfuelR, hfoldE, secNext, hs1N, hs3N, h1N, h2N, h3N, hreadyN⟩
        · refine ⟨p0, posE, mE, .Header hdr :: evsQ, none, hp0,
            by rw [hrgH, fold_step_cons msg xH xsH _ _ hstepH]; simpa using hfoldE, ?_, ?_, ?_, ?_⟩
          · unfold Dns.optScan
            simp only [List.length_map, show ¬ msg.val.length < 12 by omega, ↓reduceIte,
              show Dns.be16 wire(msg.val) 4 = c0 from rfl, show Dns.be16 wire(msg.val) 6 = c1 from rfl,
              show Dns.be16 wire(msg.val) 8 = c2 from rfl, show Dns.be16 wire(msg.val) 10 = c3 from rfl,
              hdq, hc10, hc20, hc30, Dns.scanSection]
            simpa using hoptE
          · unfold Dns.decodeLenient Dns.decodeWith
            simp only [List.length_map, show ¬ msg.val.length < 12 by omega, ↓reduceIte,
              show Dns.be16 wire(msg.val) 4 = c0 from rfl, show Dns.be16 wire(msg.val) 6 = c1 from rfl,
              show Dns.be16 wire(msg.val) 8 = c2 from rfl, show Dns.be16 wire(msg.val) 10 = c3 from rfl,
              hdq, hc10, hc20, hc30, Dns.decodeRecords, Dns.plainRRs, Dns.optCount, List.filter_nil,
              List.length_nil, show ¬ (0 > 1) by decide, Bind.bind, Except.bind, pure, Except.pure,
              throw, throwThe, MonadExceptOf.throw]
            by_cases htr : eQ = msg.val.length
            · simp only [htr, ne_eq, not_true_eq_false, ↓reduceIte]
              exact ⟨by simp, by rw [hposE, htr], hdr, evsQ, [], [], [], by simp, by simp, hqm, hhead, trivial, trivial, trivial, rfl, rfl, by decide⟩
            · simp only [htr, ne_eq, not_false_eq_true, ↓reduceIte]
              right; left; rw [hposE]; exact htr
          · intro _
            simp only [Dns.receivedQuestions, show Dns.be16 wire(msg.val) 4 = c0 from rfl, hdq]
            exact ⟨hdr, evsQ, [], by simp, by rw [questionsMatch_length msg evsQ qs hqm], hqm, hhead, fun _ h => by cases h⟩
          · intro o ho
            unfold Dns.recoveredOpt at ho
            simp only [List.length_map, show ¬ msg.val.length < 12 by omega, ↓reduceIte,
              show Dns.be16 wire(msg.val) 4 = c0 from rfl, show Dns.be16 wire(msg.val) 6 = c1 from rfl,
              show Dns.be16 wire(msg.val) 8 = c2 from rfl, show Dns.be16 wire(msg.val) 10 = c3 from rfl,
              hdq, hc10, hc20, hc30, Dns.decodeRecords, Dns.recoverAdditionalOpt, pure, Except.pure] at ho
            simp at ho
        · obtain ⟨posF, pF, evsR, errOpt, hfoldR, hallR, hoptR, hdecR, hrecR⟩ :=
            hrun_sections lRem posE mE tblQ evsQ qs secNext hposR hs1N hs3N h1N h2N h3N
              (by rw [hposE]; exact hfuelR) (by rw [hposE]; exact hdq)
              (questionsMatch_length msg evsQ qs hqm) hqm hreadyN
          refine ⟨p0, posF, pF, .Header hdr :: (evsQ ++ evsR), errOpt, hp0, ?_, hoptR, ?_, ?_, ?_⟩
          · rw [hrgH, fold_step_cons msg xH xsH _ _ hstepH, hfoldE]; simpa using hfoldR
          · cases hd : Dns.decodeLenient wire(msg.val) with
            | error _ =>
              rw [hd] at hdecR
              rcases hdecR with h | h
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
            | ok m =>
              rw [hd] at hdecR
              obtain ⟨he, hp, evsAn, evsNs, evsAr, hevs, h1, h2, h3, h4, h5, h6⟩ := hdecR
              have hm_q : m.question = qs ∧ Dns.decodeHeader wire(msg.val) = m.header := by
                unfold Dns.decodeLenient Dns.decodeWith at hd
                simp only [List.length_map, show ¬ msg.val.length < 12 by omega, ↓reduceIte,
                  show Dns.be16 wire(msg.val) 4 = c0 from rfl, hdq,
                  Bind.bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hd
                cases han : Dns.decodeRecords wire(msg.val) true (Dns.be16 wire(msg.val) 6) tblQ eQ <;>
                  rw [han] at hd <;> simp at hd
                cases hpan : Dns.plainRRs _ <;> rw [hpan] at hd <;> simp at hd
                cases hns : Dns.decodeRecords wire(msg.val) true (Dns.be16 wire(msg.val) 8) _ _ <;>
                  rw [hns] at hd <;> simp at hd
                cases hpns : Dns.plainRRs _ <;> rw [hpns] at hd <;> simp at hd
                cases har : Dns.decodeRecords wire(msg.val) true (Dns.be16 wire(msg.val) 10) _ _ with
                | error _ => rw [har] at hd; simp at hd
                | ok ar =>
                  rw [har] at hd; simp at hd
                  by_cases hoc : 1 < Dns.optCount ar.1
                  · rw [ite_eq_left hoc] at hd; cases hd
                  rw [ite_eq_right hoc] at hd
                  by_cases htr : ar.2.1 = msg.val.length
                  · rw [ite_eq_left htr] at hd; simp only [Except.ok.injEq] at hd; cases hd; exact ⟨rfl, rfl⟩
                  rw [ite_eq_right htr] at hd; cases hd
              exact ⟨he, hp, hdr, evsQ, evsAn, evsNs, evsAr, by rw [hevs]; simp [List.append_assoc],
                hm_q.2, by rw [hm_q.1]; exact hqm, hhead, h1, h2, h3, h4, h5, h6⟩
          · intro _
            simp only [Dns.receivedQuestions, show Dns.be16 wire(msg.val) 4 = c0 from rfl, hdq]
            exact ⟨hdr, evsQ, evsR, rfl, questionsMatch_length msg evsQ qs hqm, hqm, hhead, hallR⟩
          · intro o ho
            obtain ⟨hoptT, hfirst⟩ := hrecR o ho
            exact ⟨hoptT, firstOptRec_cons msg _ _ o trivial
              (firstOptRec_append msg evsQ evsR o (questionsMatch_notAdditionalOpt msg evsQ qs hqm) hfirst)⟩

/-! ## Self-contained RFC acceptance theorem (`read_message_rfc`) -/

/-- Whole-message RFC acceptance theorem for `Message::parser` and `ReadMessage`
(`run`, `next`, `end`, `opt_present`). Its statement uses only Lean core, Aeneas,
`FictionetProtoDns`, and `DnsProtoSpec` (zero local helper definitions). -/
theorem read_message_rfc (msg : Slice U8) (hmax : msg.val.length + 65600 ≤ Usize.max) :
    ∃ (p0 : dns_message.ReadMessage) (posF : Usize) (pF : dns_message.ReadMessage)
      (evs : List dns_message.Event) (errOpt : Option dns_message.Error),
      dns_message.Message.parser = ok p0 ∧
      List.foldlM
        (fun (st : Usize × dns_message.ReadMessage × List dns_message.Event ×
              Option dns_message.Error × Bool) (_ : Nat) =>
          if st.2.2.2.2 then ok st
          else do
            let (n, p1) ← dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run
              st.2.1 (Slice.drop msg st.1)
            let pos1 := core.num.Usize.saturating_add st.1 n
            let (out, p2) ←
              dns_message.ReadMessage.Insts.Fictionet_codecMachineSourceResultFedEventError.next p1
            match out with
            | some (.Ok (.More ev)) =>
              ok (pos1, p2, st.2.2.1 ++ [ev], none, false)
            | some (.Ok (.Last ev)) =>
              ok (pos1, p2, st.2.2.1 ++ [ev], none, true)
            | some (.Err e) =>
              ok (pos1, p2, st.2.2.1, some e, true)
            | none =>
              let (e, p3) ←
                dns_message.ReadMessage.Insts.Fictionet_codecParseParseEventError.end p2
              match e with
              | .Ok () => ok (pos1, p3, st.2.2.1, none, true)
              | .Err err => ok (pos1, p3, st.2.2.1, some err, true))
        (0#usize, p0, [], none, false) (List.range (msg.val.length + 2)) =
        ok (posF, pF, evs, errOpt, true) ∧
      dns_message.ReadMessage.opt_present pF =
        ok (decide ((Dns.optScan true (List.map (fun b : U8 => UInt8.ofBitVec b.bv) msg.val)).count > 0)) ∧
      Dns.ReceiverDecompressionRecommended true ∧
      (∃ res, Dns.ReceiverDecodes true (List.map (fun b : U8 => UInt8.ofBitVec b.bv) msg.val) res ∧
        res = Dns.decodeLenient (List.map (fun b : U8 => UInt8.ofBitVec b.bv) msg.val) ∧
        match res with
        | .ok m =>
          errOpt = none ∧ posF.val = msg.val.length ∧
          ∃ h evsQ evsAn evsNs evsAr,
            evs = .Header h :: (evsQ ++ evsAn ++ evsNs ++ evsAr) ∧
            Dns.decodeHeader (List.map (fun b : U8 => UInt8.ofBitVec b.bv) msg.val) = m.header ∧
            evsQ.length = m.question.length ∧
            evsAn.length = m.answer.length ∧
            evsNs.length = m.authority.length ∧
            evsAr.length = m.additional.length ∧
            Dns.plainRRs (m.answer.map .rr) = .ok m.answer ∧
            Dns.plainRRs (m.authority.map .rr) = .ok m.authority ∧
            Dns.optCount m.additional ≤ 1
        | .error _ =>
          errOpt.isSome = true ∨ posF.val ≠ msg.val.length ∨ evs = []) ∧
      (Dns.Valid (List.map (fun b : U8 => UInt8.ofBitVec b.bv) msg.val) →
        errOpt = none ∧ posF.val = msg.val.length ∧
        ∃ m, Dns.decode (List.map (fun b : U8 => UInt8.ofBitVec b.bv) msg.val) = .ok m ∧
          ∀ r ∈ m.records, r.RDataValid) ∧
      (12 ≤ msg.val.length →
        match Dns.receivedQuestions (List.map (fun b : U8 => UInt8.ofBitVec b.bv) msg.val) with
        | some qs =>
          ∃ h evsQ rest, evs = .Header h :: (evsQ ++ rest) ∧ evsQ.length = qs.length ∧
            ∀ e ∈ rest, match e with | .Record _ _ => True | _ => False
        | none =>
          errOpt.isSome = true ∧
          ∀ e ∈ evs, match e with | .Record _ _ => False | _ => True) ∧
      (∀ o, Dns.recoveredOpt true (List.map (fun b : U8 => UInt8.ofBitVec b.bv) msg.val) = some o →
        dns_message.ReadMessage.opt_present pF = ok true ∧
        ∃ rec, .Record .Additional rec ∈ evs ∧
          rec.kind = 41#u16 ∧
          rec.class.val = o.udpPayloadSize.val ∧
          rec.ttl.val / 2 ^ 24 % 256 = o.extendedRcode.val ∧
          rec.ttl.val / 2 ^ 16 % 256 = o.version.val ∧
          (rec.ttl.val / 2 ^ 15 % 2 == 1) = o.dnssecOk ∧
          rec.ttl.val % 2 ^ 15 = o.z.val ∧
          Dns.decodeOptions (List.map (fun b : U8 => UInt8.ofBitVec b.bv) msg.val)
            rec.data.end.val rec.data.start.val = .ok o.options) := by
  obtain ⟨p0, posF, pF, evs, errOpt, hp0, hfold, hopt, hdec, hqs, hrec⟩ :=
    parse_message_full msg hmax
  refine ⟨p0, posF, pF, evs, errOpt, hp0, hfold, hopt, rfl,
    ⟨Dns.decodeLenient wire(msg.val), rfl, rfl, ?_⟩, ?_, ?_,
    fun o ho => ⟨(hrec o ho).1, firstOptRec_mem msg evs o (hrec o ho).2⟩⟩
  · cases hd : Dns.decodeLenient wire(msg.val) with
    | error _ => rw [hd] at hdec; exact hdec
    | ok m =>
      rw [hd] at hdec
      obtain ⟨he, hp, h, evsQ, evsAn, evsNs, evsAr, hevs, hdh, hqm, -, hrmAn, hrmNs, hrmAr, hpan, hpns, hoc⟩ := hdec
      refine ⟨he, hp, h, evsQ, evsAn, evsNs, evsAr, hevs, hdh,
        questionsMatch_length msg evsQ m.question hqm, ?_, ?_,
        recordsMatch_length msg .Additional evsAr m.additional hrmAr, hpan, hpns, hoc⟩
      · simpa using recordsMatch_length msg .Answer evsAn (m.answer.map .rr) hrmAn
      · simpa using recordsMatch_length msg .Authority evsNs (m.authority.map .rr) hrmNs
  · rintro ⟨m, hm⟩
    have hlen := Dns.Profiles.decodeLenient_of_decode hm
    rw [hlen] at hdec
    exact ⟨hdec.1, hdec.2.1, m, hm, decode_rr_rdataValid wire(msg.val) m hm⟩
  · intro h12
    have h := hqs h12
    cases hq : Dns.receivedQuestions wire(msg.val) with
    | none => rw [hq] at h; exact ⟨h.1, h.2.1⟩
    | some qs =>
      rw [hq] at h
      obtain ⟨h', evsQ, rest, hevs, hlen, -, -, hrest⟩ := h
      exact ⟨h', evsQ, rest, hevs, hlen, hrest⟩

end DnsMessage

