module

public import FictionetProtoPrefixInt.Groups.prefix_int_Integer
public import FictionetProtoPrefixInt.Groups.prefix_int_Integer_new
public import FictionetProtoPrefixInt.Groups.prefix_int_Integer_with_limits
public import FictionetProtoPrefixInt.Groups.prefix_int_Integer_Insts_Fictionet_codecParseBytewise
public import FictionetProtoPrefixInt.Groups.prefix_int_Integer_Insts_Fictionet_codecParseBytewise_full
public import FictionetProtoPrefixInt.Groups.prefix_int_Integer_Insts_Fictionet_codecParseParseU64Error_next
public import FictionetProtoPrefixInt.Groups.prefix_int_Integer_Insts_Fictionet_codecParseParseU64Error_end
public import FictionetProtoPrefixInt.Groups.prefix_int_Integer_Insts_Fictionet_codecParseParseU64Error_reset
public import PrefixIntProofs.Effect.Constants
import all FictionetProtoPrefixInt.Groups.prefix_int_Integer_Insts_Fictionet_codecParseBytewise_full
import all FictionetProtoPrefixInt.Groups.prefix_int_Integer_Insts_Fictionet_codecParseParseU64Error_end
import all FictionetProtoPrefixInt.Groups.prefix_int_Integer_Insts_Fictionet_codecParseParseU64Error_next
import all FictionetProtoPrefixInt.Groups.prefix_int_Integer_Insts_Fictionet_codecParseParseU64Error_reset
import all FictionetProtoPrefixInt.Groups.prefix_int_Integer_new
import all FictionetProtoPrefixInt.Groups.prefix_int_Integer_with_limits

@[expose] public section

/-! # Pure effect lemmas for `Integer` construction, `full`, `next`, `end`, `reset` -/

open Aeneas Aeneas.Std Result
open fictionet_proto_prefix_int

namespace PrefixIntRefines

abbrev BI := prefix_int.Integer.Insts.Fictionet_codecParseBytewise

/-- Whether `Integer` has decided its outcome. -/
def fullF (s : prefix_int.Integer) : Bool :=
  match s.phase with
  | .Prefix => false
  | .Rest => false
  | .Done => true

theorem full_effect (s : prefix_int.Integer) :
    prefix_int.Integer.Insts.Fictionet_codecParseBytewise.full s = ok (fullF s) := by
  simp only [prefix_int.Integer.Insts.Fictionet_codecParseBytewise.full, fullF]
  cases s.phase <;> rfl

theorem next_effect (s : prefix_int.Integer) :
    prefix_int.Integer.Insts.Fictionet_codecParseParseU64Error.next s =
      ok (s.out, { s with out := none }) := by
  simp [prefix_int.Integer.Insts.Fictionet_codecParseParseU64Error.next,
    core.option.Option.take]

theorem end_effect (s : prefix_int.Integer) :
    prefix_int.Integer.Insts.Fictionet_codecParseParseU64Error.end s =
      ok (match s.phase with | .Rest => .Err .Cut | _ => .Ok (), s) := by
  unfold prefix_int.Integer.Insts.Fictionet_codecParseParseU64Error.end
  cases s.phase <;> rfl

theorem reset_effect (s : prefix_int.Integer) :
    prefix_int.Integer.Insts.Fictionet_codecParseParseU64Error.reset s =
      prefix_int.Integer.with_limits s.prefix s.max_value s.max_octets := by
  unfold prefix_int.Integer.Insts.Fictionet_codecParseParseU64Error.reset
  rfl

theorem new_effect (p : U8) :
    prefix_int.Integer.new p =
      prefix_int.Integer.with_limits p core.num.U64.MAX prefix_int.MAX_BYTES := by rfl

/-- Outcome of `Integer::with_limits` given `prefix_size p = ok q`. -/
structure WithLimitsOutcome (p : U8) (mv : U64) (mo : Usize) (q : U8)
    (s : prefix_int.Integer) : Prop where
  call : prefix_int.Integer.with_limits p mv mo = ok s
  prefixEq : s.prefix = q
  maxValueEq : s.max_value = mv
  maxOctetsEq : s.max_octets = mo
  phaseEq : s.phase = if mo.val = 0 then .Done else .Prefix
  outEq : s.out = if mo.val = 0 then some (.Err .Overflow) else none

theorem with_limits_effect {p q : U8} (hq : prefix_int.prefix_size p = ok q)
    (mv : U64) (mo : Usize) :
    ∃ s, WithLimitsOutcome p mv mo q s := by
  by_cases h0 : mo = 0#usize
  · have hv0 : mo.val = 0 := by rw [h0]; rfl
    have hcall : prefix_int.Integer.with_limits p mv mo =
        ok (prefix_int.Integer.mk q mv 0#usize 0#u64 0#u32 0#usize .Done
          (some (.Err .Overflow))) := by
      unfold prefix_int.Integer.with_limits
      simp only [hq, bind_ok, h0, ↓reduceIte]
    exact ⟨_, {
      call := hcall
      prefixEq := rfl
      maxValueEq := rfl
      maxOctetsEq := h0.symm
      phaseEq := by simp [hv0]
      outEq := by simp [hv0]
    }⟩
  · have hv0 : mo.val ≠ 0 := fun h => h0 (by scalar_tac)
    have hcall : prefix_int.Integer.with_limits p mv mo =
        ok (prefix_int.Integer.mk q mv mo 0#u64 0#u32 0#usize .Prefix none) := by
      unfold prefix_int.Integer.with_limits
      simp only [hq, bind_ok, h0, ↓reduceIte]
    exact ⟨_, {
      call := hcall
      prefixEq := rfl
      maxValueEq := rfl
      maxOctetsEq := rfl
      phaseEq := by simp [hv0]
      outEq := by simp [hv0]
    }⟩

end PrefixIntRefines
