import DnsEngine.Effect.Responder.Store.Append
import DnsEngine.Effect.Lib.Bind

/-! # RDATA in the stage

`add_record` and `zone_rows` write a record's RDATA to the front of the
stage (`Wrote`) and append it to the octets arena from there. `Front` says
what the front of the stage holds; `append_staged` is `append` of it
(`append_staged_eq`). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsEffect.Lib

namespace DnsEffect.Responder.Store

variable {M Z R B O S X : Type} (MI : responder.Memory M Z R B O S X)

/-- `write` ran on the stage of `s` and answered `w`; `s1` is `s` with the
stage as it left it. -/
inductive Wrote
    (write : Slice U8 → Result (core.result.Result Usize responder.Refusal × Slice U8))
    (s : responder.Server M Z R B O S X) (w : core.result.Result Usize responder.Refusal) :
    responder.Server M Z R B O S X → Prop
  | mk {st st1 : Slice U8} {back : Slice U8 → S}
      (open_ : MI.coreconvertAsMutSelf_StageSliceU8Inst.as_mut s.arenas.stage = ok (st, back))
      (run : write st = ok (w, st1)) :
      Wrote write s w { s with arenas := { s.arenas with stage := back st1 } }

/-- The first `len` octets of the stage are `x`. -/
inductive Front (s : responder.Server M Z R B O S X) (len : Usize) (x : Slice U8) : Prop
  | mk {st : Slice U8}
      (view : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
      (room : len.val ≤ st.length) (octets : x.val = st.val.take len.val)

/-- The first `len` octets of a slice, read as a slice. -/
theorem front_index {st x : Slice U8} {len : Usize} (room : len.val ≤ st.length)
    (octets : x.val = st.val.take len.val) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) st
      { «end» := len } = ok x := by
  obtain ⟨y, hy, hyv, -⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := len } st room)
  rw [Slice.index_SliceIndexRangeToUsizeSliceInst, hy, ok.injEq]
  exact Slice.ext _ _ (by rw [hyv, octets, List.slice_zero_j])

variable {MI} {s s1 : responder.Server M Z R B O S X} {len : Usize} {x y : Slice U8}

theorem Front.len_eq (front : Front MI s len x) : Slice.len x = len := by
  cases front with
  | mk _ room octets =>
    apply UScalar.eq_of_val_eq
    have := congrArg List.length octets
    simp only [List.length_take, Slice.length] at this room
    simp only [Slice.len_val, Slice.length]
    omega

/-- `append` keeps the stage. -/
theorem Front.append {r : core.result.Result Usize responder.Refusal} (front : Front MI s len x)
    (run : responder.store.Server.append MI s y = ok (r, s1)) : Front MI s1 len x := by
  cases front with
  | mk view room octets =>
    cases (append_effect MI s y r s1).mp run <;> exact .mk view room octets

/-- `append_staged` is `append` of the front of the stage. -/
theorem append_staged_eq (front : Front MI s len x) :
    responder.store.Server.append_staged MI s len = responder.store.Server.append MI s x := by
  cases front with
  | mk view room octets =>
    unfold responder.store.Server.append_staged responder.store.Server.append
    simp only [view, bind_ok, front_index room octets]

end DnsEffect.Responder.Store
