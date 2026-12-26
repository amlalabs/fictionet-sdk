module
public import FictionetCore
import all FictionetCore.Groups.layer_Chain_Insts_Fictionet_coreLayerLayer_prepare
import all FictionetCore.Groups.layer_prepare_lower
import all FictionetCore.Groups.layer_prepare_through
import CoreProofs.Lemmas.Counted
public section

/-! # Effect of a chain's `prepare`

`PrepareRun`: every run of `Chain::prepare`. The only proofs that unfold it,
`prepare_through` and `prepare_lower`. -/

open Aeneas Aeneas.Std Result
open fictionet_core

namespace Machines
namespace Calls

variable {L U Rq Rq' Rd N : Type}
  {lower : layer.Layer L Rq Rd N} {upper : layer.Layer U Rq' Rq N}

/-- Whose output a chain that asked its lower layer last holds. -/
@[expose] def lowerPending : Option (layer.Header Rd) → layer.Pending Rq
  | none => .Nothing
  | some _ => .Lower

/-- The lower layer's own output, noted as such. -/
theorem prepare_lower_effect {l l' : L} {pending p : layer.Pending Rq} {now : U64}
    {next : Option (layer.Header Rd)} :
    layer.prepare_lower lower l pending now = ok (next, l', p) ↔
      lower.prepare l now = ok (next, l') ∧ p = lowerPending next := by
  unfold layer.prepare_lower
  constructor
  · intro run
    obtain ⟨⟨offer, left⟩, own, run⟩ := Counted.bind_ok_inv run
    cases offer <;> cases Result.ok_injective run <;> exact ⟨own, rfl⟩
  · rintro ⟨own, rfl⟩
    cases next <;> simp [own, lowerPending]

/-- The upper layer records that its unit waits for the resolution `hop`, if any. -/
@[expose] def waitsFor (upper : layer.Layer U Rq' Rq N) (u : U) : Option U128 → Result U
  | none => ok u
  | some hop => upper.waiting_for_v6 u hop

/-- What the upper layer hears when its unit has to wait: at the lower layer's
time, or, where the lower layer asked to be asked on progress and has no output
of its own, at its next wake. -/
@[expose] def LaterTold (lower : layer.Layer L Rq Rd N) (upper : layer.Layer U Rq' Rq N) (now : U64)
    (next : Option (layer.Header Rd)) (l : L) (u u' : U) : Option layer.Retry → Prop
  | none => upper.deferred u now = ok u'
  | some (.At at_) => upper.deferred_for u now (.At at_) = ok u'
  | some .OnLowerProgress =>
    match next with
    | some _ => upper.deferred_for u now .OnLowerProgress = ok u'
    | none => ∃ wake, lower.wake l = ok wake ∧
        upper.deferred_for u now
          (if now < wake ∧ wake ≠ core.num.U64.MAX then .At wake else .OnLowerProgress) = ok u'

/-- The runs of a chain's `prepare`, from layers `l` and `u`. -/
inductive PrepareRun (lower : layer.Layer L Rq Rd N) (upper : layer.Layer U Rq' Rq N) (l : L) (u : U)
    (pending : layer.Pending Rq) (now : U64) :
    Option (layer.Header Rd) → L → U → layer.Pending Rq → Prop
  /-- The lower layer's own output goes first. -/
  | lower {hd : layer.Header Rd} {l₁ : L} (own : lower.prepare l now = ok (some hd, l₁)) :
      PrepareRun lower upper l u pending now (some hd) l₁ u .Lower
  /-- Neither layer has output. -/
  | nothing {l₁ : L} {u₁ : U} (own : lower.prepare l now = ok (none, l₁))
      (unit_ : upper.prepare u now = ok (none, u₁)) :
      PrepareRun lower upper l u pending now none l₁ u₁ .Nothing
  /-- The upper layer's unit behind the lower layer's header, padded to the
  least length it asks. -/
  | upper {unit : layer.Header Rq} {outer : layer.Header Rd} {l₁ l₂ : L} {u₁ : U} {total : Usize}
      (own : lower.prepare l now = ok (none, l₁)) (unit_ : upper.prepare u now = ok (some unit, u₁))
      (header : lower.header l₁ unit.requested = ok (.Now outer, l₂))
      (length : outer.len + unit.len = ok total) :
      PrepareRun lower upper l u pending now
        (some { outer with len := if total < outer.least then outer.least else total, least := 0#usize })
        l₂ u₁ (.Upper outer.len unit.requested total)
  /-- The unit waits: the upper layer is told, and the lower layer's own
  output, if any, goes. -/
  | later {unit : layer.Header Rq} {l₁ l₂ l₃ l₄ l₅ : L} {u₁ u₂ u₃ : U} {retry : Option layer.Retry}
      {hop : Option U128} {next : Option (layer.Header Rd)} {p : layer.Pending Rq}
      (own : lower.prepare l now = ok (none, l₁)) (unit_ : upper.prepare u now = ok (some unit, u₁))
      (header : lower.header l₁ unit.requested = ok (.Later, l₂))
      (want : lower.want_retry l₂ now unit.requested = ok (retry, l₃))
      (resolving : lower.resolving_v6 l₃ unit.requested = ok (hop, l₄))
      (waiting : waitsFor upper u₁ hop = ok u₂)
      (rest : layer.prepare_lower lower l₄ pending now = ok (next, l₅, p))
      (told : LaterTold lower upper now next l₅ u₂ u₃ retry) :
      PrepareRun lower upper l u pending now next l₅ u₃ p
  /-- The unit can never go: the upper layer is told why. -/
  | never {unit : layer.Header Rq} {l₁ l₂ l₃ : L} {u₁ u₂ : U} {why : N}
      {next : Option (layer.Header Rd)} {p : layer.Pending Rq}
      (own : lower.prepare l now = ok (none, l₁)) (unit_ : upper.prepare u now = ok (some unit, u₁))
      (header : lower.header l₁ unit.requested = ok (.Never why, l₂))
      (dropped : upper.unsent u₁ now why = ok u₂)
      (rest : layer.prepare_lower lower l₂ pending now = ok (next, l₃, p)) :
      PrepareRun lower upper l u pending now next l₃ u₂ p

/-- `prepare_through` answers the runs. -/
theorem prepare_through_effect {l l' : L} {u u' : U} {pending p : layer.Pending Rq} {now : U64}
    {answer : Option (layer.Header Rd)} :
    layer.prepare_through lower upper l u pending now = ok (answer, l', u', p) ↔
      PrepareRun lower upper l u pending now answer l' u' p := by
  constructor
  · intro run
    unfold layer.prepare_through at run
    obtain ⟨⟨offer, l₁⟩, own, run⟩ := Counted.bind_ok_inv run
    cases offer with
    | some hd =>
      cases Result.ok_injective run
      exact .lower own
    | none =>
      simp only [uncurry_apply_pair] at run
      obtain ⟨⟨unit, u₁⟩, unit_, run⟩ := Counted.bind_ok_inv run
      cases unit with
      | none =>
        cases Result.ok_injective run
        exact .nothing own unit_
      | some unit =>
        simp only [uncurry_apply_pair] at run
        obtain ⟨⟨sending, l₂⟩, header, run⟩ := Counted.bind_ok_inv run
        cases sending with
        | Now outer =>
          simp only [uncurry_apply_pair] at run
          obtain ⟨total, length, run⟩ := Counted.bind_ok_inv run
          have found := PrepareRun.upper (pending := pending) own unit_ header length
          split at run
          · rename_i short
            cases Result.ok_injective run
            rwa [ite_eq_left short] at found
          · rename_i long
            cases Result.ok_injective run
            rwa [ite_eq_right long] at found
        | Never why =>
          simp only [uncurry_apply_pair] at run
          obtain ⟨u₂, dropped, run⟩ := Counted.bind_ok_inv run
          obtain ⟨⟨next, l₃, p₁⟩, rest, run⟩ := Counted.bind_ok_inv run
          cases Result.ok_injective run
          exact .never own unit_ header dropped rest
        | Later =>
          simp only [uncurry_apply_pair] at run
          obtain ⟨⟨retry, l₃⟩, want, run⟩ := Counted.bind_ok_inv run
          simp only [uncurry_apply_pair] at run
          obtain ⟨⟨hop, l₄⟩, resolving, run⟩ := Counted.bind_ok_inv run
          simp only [uncurry_apply_pair] at run
          obtain ⟨u₂, waiting, run⟩ := Counted.bind_ok_inv run
          have waiting : waitsFor upper u₁ hop = ok u₂ := by cases hop <;> exact waiting
          obtain ⟨⟨next, l₅, p₁⟩, rest, run⟩ := Counted.bind_ok_inv run
          simp only [uncurry_apply_pair] at run
          have finish := fun u₃ told => PrepareRun.later (u₃ := u₃) own unit_ header want resolving waiting rest told
          cases retry with
          | none =>
            obtain ⟨u₃, told, run⟩ := Counted.bind_ok_inv run
            cases Result.ok_injective run
            exact finish _ told
          | some retry =>
            cases retry with
            | At at_ =>
              obtain ⟨u₃, told, run⟩ := Counted.bind_ok_inv run
              cases Result.ok_injective run
              exact finish _ told
            | OnLowerProgress =>
              cases next with
              | some hd =>
                simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true,
                  ↓reduceIte] at run
                obtain ⟨u₃, told, run⟩ := Counted.bind_ok_inv run
                cases Result.ok_injective run
                exact finish _ told
              | none =>
                simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte] at run
                obtain ⟨wake, wakes, run⟩ := Counted.bind_ok_inv run
                have told : ∃ u₃, upper.deferred_for u₂ now
                      (if now < wake ∧ wake ≠ core.num.U64.MAX then .At wake else .OnLowerProgress) = ok u₃ ∧
                    (ok (none, l₅, u₃, p₁) : Result _) = ok (answer, l', u', p) := by
                  split at run
                  · rename_i due
                    split at run
                    · rename_i some_
                      rw [ite_eq_left ⟨due, by simpa using some_⟩]
                      exact Counted.bind_ok_inv run
                    · rename_i max
                      rw [ite_eq_right fun ready => max (by simpa using ready.2)]
                      exact Counted.bind_ok_inv run
                  · rename_i due
                    rw [ite_eq_right fun ready => due ready.1]
                    exact Counted.bind_ok_inv run
                obtain ⟨u₃, told, run⟩ := told
                cases Result.ok_injective run
                exact finish _ ⟨wake, wakes, told⟩
  · intro run
    unfold layer.prepare_through
    cases run with
    | lower own => simp [own]
    | nothing own unit_ => simp [own, unit_]
    | @upper unit outer l₁ l₂ u₁ total own unit_ header length =>
      by_cases short : total < outer.least <;>
        simp only [own, unit_, header, length, short, bind_ok, uncurry_apply_pair, ↓reduceIte]
    | never own unit_ header dropped rest => simp [own, unit_, header, dropped, rest]
    | @later unit l₁ l₂ l₃ l₄ _ u₁ u₂ _ retry hop _ _ own unit_ header want resolving waiting rest told =>
      simp only [own, unit_, header, want, resolving, bind_ok, uncurry_apply_pair]
      cases hop <;> simp only [waitsFor] at waiting <;> simp only [waiting, rest, bind_ok, uncurry_apply_pair]
      all_goals
        cases retry with
        | none =>
          have told : upper.deferred u₂ now = ok u' := told
          simp only [told, bind_ok]
        | some retry =>
          cases retry with
          | At at_ =>
            have told : upper.deferred_for u₂ now (.At at_) = ok u' := told
            simp only [told, bind_ok]
          | OnLowerProgress =>
            cases answer with
            | some hd =>
              have told : upper.deferred_for u₂ now .OnLowerProgress = ok u' := told
              simp only [told, core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true,
                ↓reduceIte, bind_ok]
            | none =>
              obtain ⟨wake, wakes, told⟩ := told
              simp only [wakes, core.option.Option.is_none, Option.isNone_none, ↓reduceIte, bind_ok]
              split
              · rename_i due
                split
                · rename_i some_
                  rw [ite_eq_left ⟨due, by simpa using some_⟩] at told
                  rw [told, bind_ok]
                · rename_i max
                  rw [ite_eq_right fun ready => max (by simpa using ready.2)] at told
                  rw [told, bind_ok]
              · rename_i due
                rw [ite_eq_right fun ready => due ready.1] at told
                rw [told, bind_ok]

variable {Bl Ab Ab' Rf Ur Ur' KL KU Lesson : Type}
  {up : layer.Takes U Ab Ab' Ur Ur' Rq' Rq N KU} {lo : layer.Takes L Bl Ab Rf Ur Rq Rd N KL}
  {tells : layer.Told L Lesson} {learns : layer.Learns U Lesson}

/-- A chain's `prepare` answers the runs of its two layers. -/
theorem chain_prepare_effect {s s' : layer.Chain L U Rq' Rq N} {now : U64}
    {answer : Option (layer.Header Rd)} :
    (layer.Chain.Insts.Fictionet_coreLayerTakes up up.LayerInst lo tells learns).LayerInst.prepare s now =
        ok (answer, s') ↔
      PrepareRun lo.LayerInst up.LayerInst s.lower s.upper s.pending now answer s'.lower s'.upper s'.pending := by
  rw [← prepare_through_effect]
  simp only [layer.Chain.Insts.Fictionet_coreLayerLayer.prepare]
  constructor
  · intro run
    obtain ⟨⟨a, l, u, p⟩, through, run⟩ := Counted.bind_ok_inv run
    cases Result.ok_injective run
    exact through
  · intro through
    simp only [through, bind_ok, uncurry_apply_pair]

end Calls
end Machines
