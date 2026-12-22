module
public import Http1Engine.Effect.Rules.Slot
import all FictionetEngineHttp1.Groups.connection_Rules_blocks
@[expose] public section

/-! # Effect lemma for `connection.Rules.blocks` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (bind_eq_ok bind_tc_eq_ok itree_bind_eq_ok ok_eq_ok)

namespace Http1EngineRules

set_option autoImplicit false

variable {P : Usize}

/-- Pure blocking predicate computed for row `info` at `offset`. -/
def blocksVal (first : U64) (offset : Usize) (number : U64) (safe : Bool)
    (info : connection.Info) : Bool :=
  if info.traits.safe && safe then false
  else
    let key := core.num.U64.wrapping_add first (UScalar.cast .U64 offset)
    match info.work with
    | .Waiting => decide (key < number)
    | .Running => true
    | .Finished => false

/-- Exact run relation of `connection.Rules.blocks`. -/
inductive BlocksRun (s : connection.Rules P) (o : Usize) (number : U64) (safe b : Bool) : Prop where
  | badSlot (a : Usize) (ha : connection.Rules.slot s o = ok a) (hge : a ≥ P) (hb : b = false)
  | checked (a : Usize) (ha : connection.Rules.slot s o = ok a) (hlt : ¬ a ≥ P)
      (info : connection.Info) (hrow : s.rows.val[a.val]? = some info)
      (hb : b = blocksVal s.first o number safe info)

/-- Two-way effect lemma for `connection.Rules.blocks`. -/
theorem blocks_iff (s : connection.Rules P) (o : Usize) (number : U64) (safe b : Bool) :
    connection.Rules.blocks s o number safe = ok b ↔ BlocksRun s o number safe b := by
  unfold connection.Rules.blocks
  constructor
  · intro h
    ok_simp h
    obtain ⟨a, ha, h⟩ := h
    split at h
    · exact .badSlot a ha ‹_› (ok_eq_ok.mp h).symm
    · ok_simp h
      obtain ⟨info, hinfo, h⟩ := h
      have hrv := index_ok _ _ _ hinfo
      refine .checked a ha ‹_› info hrv ?_
      unfold blocksVal
      split at h
      · rename_i hs; simp only [hs, ↓reduceIte]; exact (ok_eq_ok.mp h).symm
      · rename_i hs
        simp only [hs]
        unfold lift at h; simp only [bind_ok] at h
        cases hw : info.work <;> rw [hw] at h <;> simp at h ⊢ <;> first | exact h | exact h.symm
  · intro h
    cases h with
    | badSlot a ha hge hb => rw [ha, Std.bind_ok]; simp [hge, hb]
    | checked a ha hlt info hrow hb =>
      rw [ha, Std.bind_ok]
      simp only [hlt, ↓reduceIte,
        Http1EngineLengthBody.array_index_usize_of_getElem? _ _ _ hrow, bind_ok]
      rw [hb]; unfold blocksVal
      by_cases hs : (info.traits.safe && safe) = true
      · simp [hs]
      · simp only [hs, lift, bind_ok]
        cases hw : info.work <;> simp

/-- A row that does not block the request is not running beside it unless both
are safe. -/
theorem blocks_ok (s : connection.Rules P) (o : Usize) (number : U64) (safe : Bool)
    (hs : s.start.val < P.val) (ho : o.val ≤ P.val)
    (h : connection.Rules.blocks s o number safe = ok false)
    (info : connection.Info) (hrow : rowAt s o.val = some info)
    (hrun : info.work = connection.Work.Running) : info.traits.safe = true ∧ safe = true := by
  cases (blocks_iff s o number safe false).mp h with
  | badSlot a ha hge _ =>
    have hsl := slot_ok s o a hs ho ha
    have := (UScalar.le_equiv _ _).mp hge; omega
  | checked a ha _ x hxv hb =>
    have hsl := slot_ok s o a hs ho ha
    have hx : x = info := by
      unfold rowAt at hrow; rw [← hsl.1] at hrow; rw [hrow] at hxv; exact (Option.some.inj hxv).symm
    subst hx
    unfold blocksVal at hb
    rw [hrun] at hb
    by_cases hsf : (x.traits.safe && safe) = true
    · simpa using hsf
    · simp [hsf] at hb

end Http1EngineRules
