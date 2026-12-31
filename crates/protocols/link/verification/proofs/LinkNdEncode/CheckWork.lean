import LinkNdEncode.SendOpts
import FictionetProtoLinkCounted.ndp_check_options_loop

open Aeneas Aeneas.Std Result Counted fictionet_proto_link

namespace LinkNdEncode

private theorem sized_progress {H : ndp.Header} {o next : ndp.NdOption} {k u : U8}
    {start size : Usize} {r : core.result.Result (ndp.NdOption × Usize) ndp.Error} {c : Nat}
    (hr : (Counted.ndp.option_sized true H o start k u).run = ok (r, c))
    (hb : core.result.Result.Insts.CoreOpsTry.branch r = ok (.Continue (next, size))) :
    8 ≤ size.val := by
  have h := (Counted.ndp.option_sized.erase true H o start k u r).mpr ⟨c, hr⟩
  cases r with
  | Err => simp [Library.result_branch_err] at hb
  | Ok x =>
    simp only [Library.result_branch_ok, ok.injEq, core.ops.control_flow.ControlFlow.Continue.injEq] at hb
    subst x
    by_cases hfit : start.val + 8 * u.val ≤ Usize.max
    case neg =>
      obtain ⟨e, he⟩ := option_sized_overflow H o start k u hfit
      rw [he] at h
      simp at h
    obtain ⟨r, he, bad, good⟩ := option_sized_sending_spec H o start k u hfit
    rw [h, ok.injEq] at he
    subst r
    by_cases hn : u.val = 0 ∨ ¬ LinkNdFacts.LengthForm k.val u.val
    · cases bad hn
    push Not at hn
    obtain ⟨_, _, eq, hv, -⟩ := good hn.1 hn.2
    cases eq
    omega

private theorem tail_length {xs tail : Slice U8} {size : Usize} {o : Option (Slice U8)}
    {r : core.result.Result (Slice U8) ndp.Error}
    (hget : core.slice.Slice.get (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
        xs { start := size } = ok o)
    (hor : core.option.Option.ok_or o ndp.Error.Cut = ok r)
    (hb : core.result.Result.Insts.CoreOpsTry.branch r = ok (.Continue tail)) :
    tail.length + size.val = xs.length := by
  simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeFromUsizeSlice.get] at hget
  split at hget <;> simp only [ok.injEq] at hget <;> subst o <;>
    simp only [core.option.Option.ok_or, ok.injEq] at hor <;> subst r
  · simp only [Library.result_branch_ok, ok.injEq,
      core.ops.control_flow.ControlFlow.Continue.injEq] at hb
    subst tail
    simp [Slice.drop, Slice.length] at *
    omega
  · simp [Library.result_branch_err] at hb

/-- Each iteration costs at most 32 steps. A successful one consumes at least
    eight octets, and the last one may refuse a shorter input. -/
private theorem loop_work (i : U128) (H : ndp.Header) (total : Usize) (xs : Slice U8) :
    Bounded (Counted.ndp.check_options_loop i H total xs) (4 * xs.length + 32) := by
  generalize hn : xs.length = n
  induction n using Nat.strong_induction_on generalizing xs with
  | _ n ih =>
    rw [Counted.ndp.check_options_loop]
    refine Bounded.bind_lift fun b _ => ?_
    split
    · exact (Bounded.pure _).mono (Nat.zero_le _)
    refine (Bounded.bind_tick (K := Counted.ndp.option_started.cost +
      (Counted.ndp.option_sized.cost + (Counted.ndp.option_fixed.whole.cost + 4 * n))) ?_).mono (by cost_norm; omega)
    refine Bounded.bind_lift fun k _ =>
      Bounded.bind (Counted.ndp.option_started.bounded i H k) fun _ =>
      Bounded.bind_lift fun cf _ => ?_
    cases cf with
    | Break => exact (Bounded.liftT _).mono (Nat.zero_le _)
    | Continue o =>
      refine Bounded.bind_lift fun _ _ => Bounded.bind_lift fun _ _ =>
        Bounded.bind_lift fun cf _ => ?_
      cases cf with
      | Break => exact (Bounded.liftT _).mono (Nat.zero_le _)
      | Continue u =>
        refine Bounded.bind_lift fun start _ =>
          Bounded.bind_dep (Counted.ndp.option_sized.bounded true H o start k u) fun _ _ hr =>
          Bounded.bind_lift fun cf hb => ?_
        cases cf with
        | Break => exact (Bounded.liftT _).mono (Nat.zero_le _)
        | Continue p =>
          obtain ⟨opt, size⟩ := p
          have hs := sized_progress hr hb
          refine Bounded.bind_lift fun fields _ =>
            Bounded.bind (Counted.ndp.option_fixed.whole.bounded opt fields true)
            fun _ => Bounded.bind_lift fun _ _ => Bounded.bind_lift fun cf _ => ?_
          cases cf with
          | Break => exact (Bounded.liftT _).mono (Nat.zero_le _)
          | Continue =>
            refine Bounded.bind_lift fun cf _ => ?_
            cases cf with
            | Break => exact (Bounded.liftT _).mono (Nat.zero_le _)
            | Continue =>
              refine Bounded.bind_lift fun _ hget => Bounded.bind_lift fun _ hor =>
                Bounded.bind_lift fun cf hb' => ?_
              cases cf with
              | Break => exact (Bounded.liftT _).mono (Nat.zero_le _)
              | Continue tail =>
                have ht := tail_length hget hor hb'
                exact (ih tail.length (by omega) tail rfl).mono (by omega)

theorem check_options_work (env : ndp.Envelope) (H : ndp.Header) (total : Usize)
    (xs : Slice U8) :
    Bounded (Counted.ndp.check_options env H total xs) (4 * xs.length + 33) := by
  unfold Counted.ndp.check_options
  refine (Bounded.bind_tick (K := 4 * xs.length + 32) ?_).mono (by omega)
  split
  · exact (Bounded.pure _).mono (Nat.zero_le _)
  · exact loop_work _ _ _ _

end LinkNdEncode
