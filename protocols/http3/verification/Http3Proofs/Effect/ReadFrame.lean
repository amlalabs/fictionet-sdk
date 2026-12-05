import Http3Proofs.Effect.FrameHeader
import Http3Proofs.Effect.ReadSettings

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effect lemmas for `http3.Frame.parser` and `http3.ReadFrame` lifecycle methods

Single owning `Effect` module for `http3.Frame.parser`,
`http3.ReadFrame.{reset, full, next, end, settle, begin}`. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_quic fictionet_proto_http3 Wire
open Http3Rfc.Pair Http3Rfc.Settings Http3Rfc.Kinds

namespace Http3Rfc.Frame

/-- Where the payload of a type is read: its integer first, a SETTINGS
payload, or octets. -/
def atOf (t : Nat) : http3.FrameAt :=
  if IdType t then .Id else if t = 4 then .Settings else .Bytes

/-- The reader after `begin` with a payload to read. -/
def begun (s : http3.ReadFrame) (H : http3.FrameHeader) : http3.ReadFrame :=
  { s with header := H, «at» := atOf H.kind.value.val, body := s.used, start := s.used, left := H.length.value }

theorem full_eq (s : http3.ReadFrame) :
    http3.ReadFrame.Insts.Fictionet_codecParseBytewise.full s =
      ok (decide (s.at = .Done) || s.out.isSome) := by
  simp only [http3.ReadFrame.Insts.Fictionet_codecParseBytewise.full, at_eq,
    core.option.Option.is_some, bind_ok]
  split <;> simp_all

theorem full_open (s : http3.ReadFrame) (ha : s.at ≠ .Done) (ho : s.out = none) :
    http3.ReadFrame.Insts.Fictionet_codecParseBytewise.full s = ok false := by
  rw [full_eq]; simp [ha, ho]

theorem next_eq (s : http3.ReadFrame) :
    http3.ReadFrame.Insts.Fictionet_codecMachineSourceResultFedFrameError.next s =
      ok (s.out, { s with out := none }) := rfl

theorem settle_none (s : http3.ReadFrame) : http3.ReadFrame.settle s (.Ok none) = ok s := rfl

theorem settle_some (s : http3.ReadFrame) (f : http3.Frame) :
    http3.ReadFrame.settle s (.Ok (some f)) = ok { s with «at» := .Done, out := some (.Ok (.Last f)) } := rfl

theorem settle_err (s : http3.ReadFrame) (e : http3.Error) :
    http3.ReadFrame.settle s (.Err e) = ok { s with «at» := .Done, out := some (.Err e) } := rfl

theorem end_cut (s : http3.ReadFrame) (ha : s.at ≠ .Done) (hu : s.used.val ≠ 0) :
    ∃ e s', http3.ReadFrame.Insts.Fictionet_codecParseParseFrameError.end s = ok (.Err e, s') := by
  have hu' : ¬ s.used = 0#usize := fun e => hu (by rw [e]; rfl)
  refine ⟨.Shape .Cut, s, ?_⟩
  simp only [http3.ReadFrame.Insts.Fictionet_codecParseParseFrameError.end, at_eq, ha,
    decide_false, Bool.false_eq_true, ↓reduceIte, hu', core.convert.IntoFrom.into,
    error_from_flaw, bind_ok]

theorem len_zero (H : http3.FrameHeader) : H.length.value = 0#u64 ↔ H.length.value.val = 0 :=
  ⟨fun h => by rw [h]; rfl, fun h => UScalar.eq_of_val_eq (by rw [h]; rfl)⟩

theorem gt_lim (n l : U64) : n > l ↔ l.val < n.val := by
  constructor <;> intro h <;> scalar_tac

/-- Closes a case of `begin_eq` whose frame type is a literal. -/
macro "begin_lit" : tactic => `(tactic| (
  (try simp_all (config := { decide := true }) [OverLimit, gt_lim, at_eq, len_zero])
  all_goals (try (split <;> (try (rename_i heq; exfalso; revert heq; decide)) <;> (try omega)))
  all_goals (try (split <;> (try (rename_i heq; exfalso; revert heq; decide)) <;> (try omega)))
  all_goals (try simp_all (config := { decide := true }) [IdType, at_eq, len_zero])
  all_goals (try rfl)))

/-- `begin` on a header: refused when the reader keeps no room for its
payload; then, with a payload, ready to read it; with none, refused when the
type's payload starts with an integer, else finished. -/
theorem begin_eq (s : http3.ReadFrame) (H : http3.FrameHeader) :
    (OverLimit H.kind.value.val H.length.value.val →
      http3.ReadFrame.begin s H = ok (.Err .Limit, { s with header := H })) ∧
    (¬ OverLimit H.kind.value.val H.length.value.val → H.length.value.val ≠ 0 →
      http3.ReadFrame.begin s H = ok (.Ok none, begun s H)) ∧
    (¬ OverLimit H.kind.value.val H.length.value.val → H.length.value.val = 0 →
      IdType H.kind.value.val → http3.ReadFrame.begin s H = ok (.Err .Length, begun s H)) ∧
    (¬ OverLimit H.kind.value.val H.length.value.val → H.length.value.val = 0 →
      ¬ IdType H.kind.value.val →
      http3.ReadFrame.begin s H = (do
        let (r, s1) ← http3.ReadFrame.finish (begun s H)
        match r with
        | .Ok v => ok (.Ok (some v), s1)
        | .Err e => ok (.Err e, s1))) := by
  obtain ⟨lim⟩ := local_limit_eq H.kind.value
  have ho := lim.eq
  have h4 := lim.on_settings
  have hp := lim.on_priority
  have hn := lim.on_other
  have hz := len_zero H
  unfold http3.ReadFrame.begin begun atOf
  rw [ho, bind_ok]
  have lit : ∀ n : Nat, ∀ lit : U64, lit.val = n → H.kind.value.val = n → H.kind.value = lit :=
    fun n lit hl h => UScalar.eq_of_val_eq (by rw [h, hl])
  by_cases t4 : H.kind.value.val = 4
  · obtain ⟨l, hl_eq, hl⟩ := h4 t4
    rw [hl_eq]
    simp only [lit 4 4#u64 rfl t4]
    refine ⟨fun h => ?_, fun h hn0 => ?_, fun h hz0 hid => ?_, fun h hz0 hid => ?_⟩ <;>
      begin_lit
  by_cases tp : H.kind.value.val = 984832 ∨ H.kind.value.val = 984833
  · obtain ⟨l, hl_eq, hl⟩ := hp tp
    rw [hl_eq]
    rcases tp with tp | tp
    · simp only [lit _ 984832#u64 rfl tp]
      refine ⟨fun h => ?_, fun h hn0 => ?_, fun h hz0 hid => ?_, fun h hz0 hid => ?_⟩ <;>
        begin_lit
    · simp only [lit _ 984833#u64 rfl tp]
      refine ⟨fun h => ?_, fun h hn0 => ?_, fun h hz0 hid => ?_, fun h hz0 hid => ?_⟩ <;>
        begin_lit
  have hq1 : H.kind.value.val ≠ 984832 := fun h => tp (Or.inl h)
  have hq2 : H.kind.value.val ≠ 984833 := fun h => tp (Or.inr h)
  rw [hn t4 hq1 hq2]
  have hnl : ¬ OverLimit H.kind.value.val H.length.value.val := by
    simp [OverLimit, t4, hq1, hq2]
  refine ⟨fun h => absurd h hnl, ?_⟩
  simp only [hnl, not_false_eq_true, forall_const]
  by_cases t3 : H.kind.value.val = 3
  · simp only [lit 3 3#u64 rfl t3]
    refine ⟨fun hn0 => ?_, fun hz0 hid => ?_, fun hz0 hid => ?_⟩ <;> begin_lit
  by_cases t5 : H.kind.value.val = 5
  · simp only [lit 5 5#u64 rfl t5]
    refine ⟨fun hn0 => ?_, fun hz0 hid => ?_, fun hz0 hid => ?_⟩ <;> begin_lit
  by_cases t7 : H.kind.value.val = 7
  · simp only [lit 7 7#u64 rfl t7]
    refine ⟨fun hn0 => ?_, fun hz0 hid => ?_, fun hz0 hid => ?_⟩ <;> begin_lit
  by_cases t13 : H.kind.value.val = 13
  · simp only [lit 13 13#u64 rfl t13]
    refine ⟨fun hn0 => ?_, fun hz0 hid => ?_, fun hz0 hid => ?_⟩ <;> begin_lit
  have hnid : ¬ IdType H.kind.value.val := by simp [IdType, t3, t5, t7, t13, hq1, hq2]
  have ht4 : ¬ IdType 4 := by decide
  refine ⟨fun hn0 => ?_, fun hz0 hid => absurd hid hnid, fun hz0 hid => ?_⟩ <;>
  split <;> first
    | (rename_i heq; exact absurd (by rw [heq]; rfl) t3)
    | (rename_i heq; exact absurd (by rw [heq]; rfl) t5)
    | (rename_i heq; exact absurd (by rw [heq]; rfl) t7)
    | (rename_i heq; exact absurd (by rw [heq]; rfl) t13)
    | (rename_i heq; exact absurd (by rw [heq]; rfl) hq1)
    | (rename_i heq; exact absurd (by rw [heq]; rfl) hq2)
    | (rename_i heq; exact absurd (by rw [heq]; rfl) t4)
    | skip
  · simp only [bind_ok, hz, hn0, ↓reduceIte, hnid, t4]
  · simp only [bind_ok, hz, hz0, ↓reduceIte, hnid, t4, at_eq]
    rfl

/-- Fields of a fresh `ReadFrame` state from `Frame.parser` or `ReadFrame.reset`. -/
structure FrameFresh (s : http3.ReadFrame) : Prop where
  at_header : s.at = .Header
  out_none : s.out = none
  used_zero : s.used.val = 0
  head_first : PairFirst s.head []
  int_fresh : IntOn s.integer []
  set_fresh : SettingsFresh s.settings

theorem frame_parser_eff : ∃ s, http3.Frame.parser = ok s ∧ FrameFresh s := by
  obtain ⟨rp, hrp, hf⟩ := new_first FPI
  obtain ⟨rs, hrs, hset⟩ := settings_parser_eff
  refine ⟨_, by simp only [http3.Frame.parser, frameHeader_parser_eq, hrp, default_eq, hrs,
      bind_ok]; rfl,
    { at_header := rfl, out_none := rfl, used_zero := rfl,
      head_first := hf, int_fresh := empty_on, set_fresh := hset }⟩

theorem frame_reset_eff (s : http3.ReadFrame) :
    ∃ s0, http3.ReadFrame.Insts.Fictionet_codecParseParseFrameError.reset s = ok s0 ∧
      FrameFresh s0 := by
  obtain ⟨rp, hrp, hf⟩ := new_first FPI
  obtain ⟨rs, hrs, hset⟩ := settings_reset_eff s.settings
  refine ⟨_, by simp only [http3.ReadFrame.Insts.Fictionet_codecParseParseFrameError.reset,
      frameHeader_parser_eq, hrp, default_eq, hrs, bind_ok]; rfl,
    { at_header := rfl, out_none := rfl, used_zero := rfl,
      head_first := hf, int_fresh := empty_on, set_fresh := hset }⟩

/-- `ReadFrame::reset` is `Frame::parser()`, but for the SETTINGS reader's
identifiers, which are the ones it was given. -/
theorem frame_reset_is_parser_eff (s : http3.ReadFrame) :
    http3.ReadFrame.Insts.Fictionet_codecParseParseFrameError.reset s =
      (do
        let p ← http3.Frame.parser
        ok { p with settings := { p.settings with ids := s.settings.ids } }) := by
  unfold http3.Frame.parser
    http3.ReadFrame.Insts.Fictionet_codecParseParseFrameError.reset
  rw [settings_reset_is_parser_eff]
  simp

end Http3Rfc.Frame
