import Library
import DnsEngine.Effect.Responder.Names.Copy
import DnsEngine.Effect.Responder.Store.Scan
import DnsEngine.Effect.Responder.Store.Try

/-! # `data::put`, the one place proofs read it

`put out at x` writes `x` to `out[at..]` and answers where it ends, or
refuses. The writers of RDATA are chains of it; `Written` is what such a chain
has done so far, `put_written` the last link of it and `put_try` any other. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsEffect.Lib

set_option autoImplicit false

namespace DnsEffect.Responder.Store

/-- `out`, `L` octets long, after a writer answered `w`: on success it
wrote `octets` to the front and answered how many. It refuses if they do not
fit or if they are `wrong`. -/
structure Written (wrong : Prop) (L : Nat) (octets : List U8) (w : core.result.Result Usize responder.Refusal)
    (out : Slice U8) : Prop where
  length_eq : out.length = L
  front : ∀ n, w = .Ok n → n.val = octets.length ∧ n.val ≤ L ∧ out.val.take n.val = octets
  refused : ∀ why, w = .Err why → why = .NoRoom ∧ L < octets.length ∨ why = .Data ∧ wrong

variable {wrong : Prop}

theorem Written.start (out : Slice U8) : Written wrong out.length [] (.Ok 0#usize) out where
  length_eq := rfl
  front := by rintro _ ⟨⟩; simp
  refused := nofun

/-- `put` after `octets`. -/
theorem put_written {L : Nat} {octets : List U8} {at_ : Usize} {out out' x : Slice U8}
    {w : core.result.Result Usize responder.Refusal} (before : Written wrong L octets (.Ok at_) out)
    (run : responder.data.put out at_ x = ok (w, out')) : Written wrong L (octets ++ x.val) w out' := by
  obtain ⟨at_eq, -, held⟩ := before.front at_ rfl
  have long := before.length_eq
  unfold responder.data.put at run
  obtain ⟨⟨b, out1⟩, copy, run⟩ := bind_ok_iff.mp run
  cases (DnsEffect.Responder.Names.copy_effect ..).mp copy with
  | refused misfit =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj run)
    refine ⟨long, nofun, ?_⟩
    rintro _ ⟨⟩
    simp only [Slice.len_val, Slice.length] at misfit long
    exact .inl ⟨rfl, by simp only [List.length_append]; scalar_tac⟩
  | copied fitsX fitsOut written =>
    obtain ⟨n, sum, n_eq⟩ := Library.usize_add_ok at_ (Slice.len x) (by scalar_tac)
    simp only [sum, bind_ok] at run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj run)
    simp only [Slice.len_val, Slice.length] at fitsOut n_eq long
    refine ⟨?_, ?_, nofun⟩
    · simp only [Slice.length, written]
      rw [DnsEffect.Responder.Names.copied_length _ _ _ _ _ (by simp) (by simpa using fitsOut), long]
    · rintro _ ⟨⟩
      refine ⟨by simp [n_eq, at_eq], by omega, ?_⟩
      rw [written, DnsEffect.Responder.Names.copied]
      exact (List.take_left' (by simp; omega)).trans (by simp [held])

/-- `put` writes what there is room for. -/
theorem put_takes {L : Nat} {octets : List U8} {at_ : Usize} {out x : Slice U8} (before : Written wrong L octets (.Ok at_) out)
    (room : octets.length + x.length ≤ L) :
    ∃ n out', responder.data.put out at_ x = ok (.Ok n, out') ∧ Written wrong L (octets ++ x.val) (.Ok n) out' := by
  obtain ⟨at_eq, -, -⟩ := before.front at_ rfl
  have long := before.length_eq
  obtain ⟨n, sum, -⟩ := Library.usize_add_ok at_ (Slice.len x) (by scalar_tac)
  have fits : at_.val + (Slice.len x).val ≤ out.length := by simp only [Slice.len_val]; omega
  let out' : Slice U8 := Slice.from (DnsEffect.Responder.Names.copied x.val out.val (0#usize).val at_.val (Slice.len x).val) (by
    rw [DnsEffect.Responder.Names.copied_length _ _ _ _ _ (by simp) (by simpa [Slice.length] using fits)]; exact out.property)
  have copy := (DnsEffect.Responder.Names.copy_effect x 0#usize (Slice.len x) out at_ true out').mpr (.copied (by simp) fits (Slice.from_val _ _))
  have run : responder.data.put out at_ x = ok (.Ok n, out') := by
    unfold responder.data.put
    simp only [copy, bind_ok, uncurry_apply_pair, sum, ↓reduceIte]
  exact ⟨n, out', run, put_written before run⟩

/-- One `put(out, at, x)?` of a writer: what comes after it is reached only
once `x` is written. -/
theorem put_try {L : Nat} {octets all : List U8} {at_ : Usize} {out out' x : Slice U8}
    {w : core.result.Result Usize responder.Refusal}
    {next : Usize → Slice U8 → Result (core.result.Result Usize responder.Refusal × Slice U8)}
    (run : (do
      let (r, out1) ← responder.data.put out at_ x
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue v => next v out1
      | core.ops.control_flow.ControlFlow.Break e =>
        let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Usize
          (core.convert.FromSame responder.Refusal) e
        ok (r1, out1)) = ok (w, out'))
    (before : Written wrong L octets (.Ok at_) out)
    (after : ∀ v out1, Written wrong L (octets ++ x.val) (.Ok v) out1 → next v out1 = ok (w, out') →
      Written wrong L all w out')
    (within : (octets ++ x.val).length ≤ all.length := by simp only [List.length_append]; omega) : Written wrong L all w out' := by
  obtain ⟨⟨r, out1⟩, put, run⟩ := bind_ok_iff.mp run
  have written := put_written before put
  cases r with
  | Ok v =>
    simp only [uncurry_apply_pair, branch_ok, bind_ok] at run
    exact after v out1 written run
  | Err e =>
    simp only [uncurry_apply_pair, branch_err, bind_ok, from_residual_err] at run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj run)
    exact ⟨written.length_eq, nofun, fun why refused => (written.refused why refused).imp_left fun short => ⟨short.1, by omega⟩⟩

end DnsEffect.Responder.Store
