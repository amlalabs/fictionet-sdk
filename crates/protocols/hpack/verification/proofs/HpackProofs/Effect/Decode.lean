module

public import HpackProofs.Effect.Rep
import all FictionetProtoHpack.Groups.decoder_Decoder_decode_loop
import all FictionetProtoHpack.Groups.decoder_unconstrained

@[expose] public section

set_option autoImplicit false

/-! # Effect lemmas for `decoder.Decoder.decode` and `decode_loop`

Single owning `Effect` module for `decoder.unconstrained`,
`decoder.Decoder.decode_loop`, and `decoder.Decoder.decode`. -/

open Aeneas Aeneas.Std Result
open Library
open fictionet_proto_hpack
open PrefixIntRefines (oct)

namespace HpackRefines

variable {O R : Type} [so : Store O U8] [sr : Store R table.Row]

/-- What the decoding loop may end with, for the whole block. -/
def LoopResult (L : Hpack.Limits) (budget : Nat) (c₀ : Hpack.Ctx) (bs : Hpack.Bytes)
    (d' : decoder.Decoder O R) (out' : decoder.Fields) :
    core.result.Result Unit decoder.DecodeError → Prop
  | .Ok () => interleave L bs.length true false c₀.pendingMin.isNone c₀ bs =
      some (fieldsOf out', ctxOf d') ∧ DecoderHolds d' ∧ charge (fieldsOf out') ≤ budget
  | .Err .Compression => interleave L bs.length true false c₀.pendingMin.isNone c₀ bs = none
  | .Err .TooLarge => interleave L bs.length true false c₀.pendingMin.isNone c₀ bs = none ∨
      Exceeds L budget c₀ bs

theorem octs_drop_ne (block : Slice U8) (pos : Nat) (h : pos < block.length) :
    octs (block.val.drop pos) ≠ [] := by
  simp [octs]; simp only [Slice.length] at h; omega

/-- Named result of `decoder.Decoder.decode_loop`. -/
structure DecodeLoopOut (d₀ d : decoder.Decoder O R) (block : Slice U8) (budget : Nat)
    (out : decoder.Fields) (cursor : decoder.Cursor) where
  res : core.result.Result Unit decoder.DecodeError
  decoder' : decoder.Decoder O R
  out' : decoder.Fields
  loop_eq : decoder.Decoder.decode_loop so.r so.m sr.r sr.m d block out cursor =
    ok (res, decoder', out')
  budget_eq : out'.budget = out.budget
  holds : FieldsHolds out'
  loop_res : LoopResult (limitsOf d₀.limits) budget (ctxOf d₀) (octs block.val) decoder' out' res
  limits_ok : res = .Ok () → decoder'.limits = d₀.limits

theorem decode_loop_spec (d₀ : decoder.Decoder O R) (block : Slice U8) (budget : Nat) :
    ∀ (k : Nat) (d : decoder.Decoder O R) (cursor : decoder.Cursor) (out : decoder.Fields)
      (done : List Hpack.Decoded),
      block.length - cursor.at.val = k → cursor.at.val ≤ block.length →
      BlockHolds d → d.limits = d₀.limits → d.limit = d₀.limit → d.pending_min = d₀.pending_min →
      (cursor.met = true → d.max_size.val ≤ d.limit.val) →
      Arena out done [] → out.budget.val = budget →
      Progress (limitsOf d₀.limits) budget (ctxOf d₀) (octs block.val)
        (decide (cursor.at.val = 0)) cursor.started cursor.met (ctxOf d)
        (octs (block.val.drop cursor.at.val)) done →
      Nonempty (DecodeLoopOut d₀ d block budget out cursor)
  | k, d, cursor, out, done, hk, hle, hd, hlim, hlimit, hpend, hmet, ha, hb, hp => by
    by_cases hlt : cursor.at.val < block.length
    · have c : cursor.at < Slice.len block := (UScalar.lt_equiv _ _).mpr (by simpa using hlt)
      obtain ⟨ro⟩ := representation_spec d hd block cursor out ha hlt hmet
      have hres := ro.rep_res
      rw [hlim] at hres
      have hne := octs_drop_ne block cursor.at.val hlt
      cases hrr : ro.res with
      | Ok u =>
        cases u
        rw [hrr] at hres
        obtain ⟨rok⟩ := hres
        have ok_step := ro.on_ok hrr
        have hfit : charge (done ++ rok.out_opt.toList) ≤ budget := by
          rw [← hb, ← ro.budget_eq]; exact rok.arena.within
        have hp2 := hp.next rok.read_eq rok.step_eq hfit
        rw [← rok.started_eq, ← rok.met_eq] at hp2
        have h0 : decide (ro.cursor'.at.val = 0) = false := by
          have := ok_step.at_lt; simp; omega
        rw [← h0] at hp2
        have := ok_step.at_lt
        obtain ⟨dl2⟩ := decode_loop_spec d₀ block budget
          (block.length - ro.cursor'.at.val) ro.decoder' ro.cursor' ro.out'
          (done ++ rok.out_opt.toList) rfl ok_step.at_le ok_step.holds
          (ok_step.limits_eq.trans hlim) (ok_step.limit_eq.trans hlimit)
          (ok_step.pending_eq.trans hpend) ok_step.met_ok rok.arena
          (by rw [ro.budget_eq, hb]) hp2
        exact ⟨{
          res := dl2.res
          decoder' := dl2.decoder'
          out' := dl2.out'
          loop_eq := by
            rw [decoder.Decoder.decode_loop]
            simp only [c, ↓reduceIte, ro.eq, hrr, bind_ok, uncurry_apply_pair, dl2.loop_eq]
          budget_eq := dl2.budget_eq.trans ro.budget_eq
          holds := dl2.holds
          loop_res := dl2.loop_res
          limits_ok := dl2.limits_ok
        }⟩
      | Err e =>
        rw [hrr] at hres
        cases e with
        | Compression =>
          exact ⟨{
            res := .Err .Compression
            decoder' := ro.decoder'
            out' := ro.out'
            loop_eq := by
              rw [decoder.Decoder.decode_loop]
              simp only [c, ↓reduceIte, ro.eq, hrr, bind_ok, uncurry_apply_pair]
            budget_eq := ro.budget_eq
            holds := ro.holds
            loop_res := hp.dead (interleave_rep_none _ _ _ _ _ _ hne hres)
            limits_ok := fun h => absurd h (by simp)
          }⟩
        | TooLarge =>
          exact ⟨{
            res := .Err .TooLarge
            decoder' := ro.decoder'
            out' := ro.out'
            loop_eq := by
              rw [decoder.Decoder.decode_loop]
              simp only [c, ↓reduceIte, ro.eq, hrr, bind_ok, uncurry_apply_pair]
            budget_eq := ro.budget_eq
            holds := ro.holds
            loop_res := by
              rcases hres with hn | tl
              · exact Or.inl (hp.dead (interleave_rep_none _ _ _ _ _ _ hne hn))
              · obtain ⟨tl⟩ := tl
                exact Or.inr (hp.field tl.read_eq tl.step_eq (by rw [← hb]; exact tl.over))
            limits_ok := fun h => absurd h (by simp)
          }⟩
    · have c : ¬ cursor.at < Slice.len block := fun c => hlt (by
        have := (UScalar.lt_equiv _ _).mp c; simpa using this)
      have hnil : octs (block.val.drop cursor.at.val) = [] := by
        simp [octs]; simp only [Slice.length] at hlt hle; omega
      rw [hnil] at hp
      have hfin := hp.finish
      have hdone := ha.fieldsOf_eq
      cases hm : cursor.met with
      | true =>
        rw [hm] at hfin
        simp only [↓reduceIte] at hfin
        exact ⟨{
          res := .Ok ()
          decoder' := { d with pending_min := none }
          out' := out
          loop_eq := by
            rw [decoder.Decoder.decode_loop]
            simp only [c, ↓reduceIte, hm]
          budget_eq := rfl
          holds := ha.holds
          loop_res := ⟨by rw [hfin, hdone]; rfl,
            { toBlockHolds := {
                table := hd.table, size := hd.size, max_room := hd.max_room
                limit_room := hd.limit_room, pending_le := fun m h => absurd h (by simp), one := hd.one }
              settled := fun _ => hmet hm
              below := fun m h => absurd h (by simp) },
            by rw [hdone, ← hb]; exact ha.within⟩
          limits_ok := fun _ => hlim
        }⟩
      | false =>
        rw [hm] at hfin
        simp only [Bool.false_eq_true, ↓reduceIte] at hfin
        exact ⟨{
          res := .Err .Compression
          decoder' := d
          out' := out
          loop_eq := by
            rw [decoder.Decoder.decode_loop]
            simp only [c, ↓reduceIte, hm, Bool.false_eq_true]
          budget_eq := rfl
          holds := ha.holds
          loop_res := hfin
          limits_ok := fun h => absurd h (by simp)
        }⟩
  termination_by k => k
  decreasing_by omega

/-- Named result of `decoder.Decoder.decode`. -/
structure DecodeOut (d : decoder.Decoder O R) (block : Slice U8) (out : decoder.Fields) where
  res : core.result.Result Unit decoder.DecodeError
  decoder' : decoder.Decoder O R
  out' : decoder.Fields
  eq : decoder.Decoder.decode so.r so.m sr.r sr.m d block out = ok (res, decoder', out')
  holds : FieldsHolds out'
  budget_eq : out'.budget = out.budget
  loop_res : LoopResult (limitsOf d.limits) out.budget.val (ctxOf d) (octs block.val) decoder' out' res
  limits_ok : res = .Ok () → decoder'.limits = d.limits

/-- What `decode` gives, against `interleave`. -/
theorem decode_spec (d : decoder.Decoder O R) (hd : DecoderHolds d) (block : Slice U8)
    (out : decoder.Fields) (ho : FieldsHolds out) :
    Nonempty (DecodeOut d block out) := by
  obtain ⟨out1, hc, ha1, hb1⟩ := clear_holds out ho
  have hp := Progress.start (limitsOf d.limits) out.budget.val (ctxOf d) (octs block.val)
  have hpn : (ctxOf d).pendingMin.isNone = d.pending_min.isNone := by
    simp only [ctxOf]; cases d.pending_min <;> rfl
  rw [hpn] at hp
  have hp' : Progress (limitsOf d.limits) out.budget.val (ctxOf d) (octs block.val)
      (decide ((0#usize : Usize).val = 0)) false d.pending_min.isNone (ctxOf d)
      (octs (block.val.drop (0#usize : Usize).val)) [] := by
    simpa using hp
  obtain ⟨dl⟩ := decode_loop_spec d block out.budget.val _ d
    (decoder.Cursor.mk 0#usize false d.pending_min.isNone) out1 [] rfl
    (by simp) hd.toBlockHolds rfl rfl rfl
    (fun hm => hd.settled (by simpa using hm)) ha1 (by rw [hb1]) hp'
  exact ⟨{
    res := dl.res
    decoder' := dl.decoder'
    out' := dl.out'
    eq := by
      unfold decoder.Decoder.decode
      simp only [hc, decoder.unconstrained, core.option.Option.is_none, bind_ok]
      exact dl.loop_eq
    holds := dl.holds
    budget_eq := dl.budget_eq.trans hb1
    loop_res := dl.loop_res
    limits_ok := dl.limits_ok
  }⟩

/-! ## Loop work characterization (`decode_loop`) -/

namespace Work

/-- The iterations of `decode_loop`, the final check included. -/
inductive DecodeIter (block : Slice U8) : decoder.Decoder O R → decoder.Fields → decoder.Cursor → Nat →
    Status × decoder.Decoder O R × decoder.Fields → Prop
  | met {d : decoder.Decoder O R} {out : decoder.Fields} {c : decoder.Cursor}
      (h : ¬ c.at < Slice.len block) (hm : c.met = true) :
      DecodeIter block d out c 1 (.Ok (), { d with pending_min := none }, out)
  | unmet {d : decoder.Decoder O R} {out : decoder.Fields} {c : decoder.Cursor}
      (h : ¬ c.at < Slice.len block) (hm : c.met = false) :
      DecodeIter block d out c 1 (.Err .Compression, d, out)
  | fail {d d1 : decoder.Decoder O R} {out o1 : decoder.Fields} {c c1 : decoder.Cursor}
      {x : decoder.DecodeError} (h : c.at < Slice.len block)
      (hr : decoder.Decoder.representation so.r so.m sr.r sr.m d block c out = ok (.Err x, d1, c1, o1)) :
      DecodeIter block d out c 1 (.Err x, d1, o1)
  | step {d d1 : decoder.Decoder O R} {out o1 : decoder.Fields} {c c1 : decoder.Cursor} {n : Nat}
      {r : Status × decoder.Decoder O R × decoder.Fields} (h : c.at < Slice.len block)
      (hr : decoder.Decoder.representation so.r so.m sr.r sr.m d block c out = ok (.Ok (), d1, c1, o1))
      (rest : DecodeIter block d1 o1 c1 n r) : DecodeIter block d out c (n + 1) r

theorem DecodeIter.realizes {block : Slice U8} {d : decoder.Decoder O R} {out : decoder.Fields}
    {c : decoder.Cursor} {n : Nat} {r : Status × decoder.Decoder O R × decoder.Fields}
    (run : DecodeIter block d out c n r) : decoder.Decoder.decode_loop so.r so.m sr.r sr.m d block out c = ok r := by
  induction run with
  | met h hm => rw [decoder.Decoder.decode_loop]; simp [h, hm]
  | unmet h hm => rw [decoder.Decoder.decode_loop]; simp [h, hm]
  | fail h hr => rw [decoder.Decoder.decode_loop]; simp [h, hr]
  | step h hr rest ih => rw [decoder.Decoder.decode_loop]; simp [h, hr, ih]

/-- The decoding loop iterates at most once per octet of the block, plus
one: every representation reads at least one octet. -/
theorem decode_iterations (block : Slice U8) : ∀ (k : Nat) (d : decoder.Decoder O R)
    (cursor : decoder.Cursor) (out : decoder.Fields) (done : List Hpack.Decoded),
    block.length - cursor.at.val = k → cursor.at.val ≤ block.length → BlockHolds d →
    (cursor.met = true → d.max_size.val ≤ d.limit.val) → Arena out done [] →
    ∃ n r, DecodeIter block d out cursor n r ∧ n ≤ block.length - cursor.at.val + 1 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro d cursor out done hk hle hd hmet ha
    by_cases hlt : cursor.at.val < block.length
    · have c : cursor.at < Slice.len block := (UScalar.lt_equiv _ _).mpr (by simpa using hlt)
      obtain ⟨ro⟩ := representation_spec d hd block cursor out ha hlt hmet
      have hres := ro.rep_res
      cases hrr : ro.res with
      | Ok u =>
        cases u
        rw [hrr] at hres
        obtain ⟨rok⟩ := hres
        have ok_step := ro.on_ok hrr
        have hlt' := ok_step.at_lt
        obtain ⟨n, r, run, hn⟩ := ih (block.length - ro.cursor'.at.val) (by omega) ro.decoder'
          ro.cursor' ro.out' _ rfl ok_step.at_le ok_step.holds ok_step.met_ok rok.arena
        have hrep : decoder.Decoder.representation so.r so.m sr.r sr.m d block cursor out =
            ok (.Ok (), ro.decoder', ro.cursor', ro.out') := by rw [← hrr]; exact ro.eq
        exact ⟨n + 1, r, DecodeIter.step c hrep run, by omega⟩
      | Err x =>
        have hrep : decoder.Decoder.representation so.r so.m sr.r sr.m d block cursor out =
            ok (.Err x, ro.decoder', ro.cursor', ro.out') := by rw [← hrr]; exact ro.eq
        exact ⟨1, _, DecodeIter.fail c hrep, by omega⟩
    · have c : ¬ cursor.at < Slice.len block := fun c => hlt (by
        have := (UScalar.lt_equiv _ _).mp c; simpa using this)
      cases hm : cursor.met with
      | true => exact ⟨1, _, DecodeIter.met c hm, by omega⟩
      | false => exact ⟨1, _, DecodeIter.unmet c hm, by omega⟩

end Work

end HpackRefines
