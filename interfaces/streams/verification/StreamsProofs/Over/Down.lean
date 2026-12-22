module
public import StreamsProofs.Over.Send
import all Aeneas.Std.Primitives
import all Init.Internal.Order.Basic
import all FictionetInterfaceStreams.Groups.over_Over_down_loop
import all FictionetInterfaceStreams.Groups.over_Over_next_command
@[expose] public section

/-! # `Over::down`, function by function

`down` passes the user's writes and controls down, in order, while the
provider takes them: a held write is SENT (`write_some`), a held control is
called (`carry_control`), and with nothing held the command closure's next
command is held (`next_command`). A command the provider answers `Waits`
stays held for the next call. -/

open Aeneas Aeneas.Std Aeneas.Data.Coinductive Result
open fictionet_interface_streams
open fictionet_interface_byte_stream (Event Command Control ReceiveEnd Failure)
open Machines.Streams

namespace Streams.Over

section Down

variable {S B P N T I C Q : Type}
  {asRef : core.convert.AsRef B (Slice U8)} {cl : core.clone.Clone B}
  {cm : core.ops.function.FnMut Q Unit (Option (Command B))}
  {ip : InPlace P S N} {cs : Calls P S Unit T I C} {en : over.Ending N}

/-- The user's next command, held: a write to copy, or a control to call. -/
theorem next_command_ok {o o' : over.Over S B} {u u' : Q} {going : Bool}
    (hout : o.out = none) (hctl : o.control = none)
    (h : over.Over.next_command asRef cl cm o u = ok (going, o', u')) :
    o'.slot = o.slot ∧ ∃ acts,
      Gives cm u acts u' ∧ (∀ a ∈ acts, (∃ c, a = .gave c) ∨ a = .idle) ∧
      heldOp o'.control = acts.flatMap control ∧
      (∀ sp, o'.out = some sp → going = true ∧ acts = [.gave (.Write sp)]) ∧
      (o'.out = none → ∀ a ∈ acts, ∀ sp, a ≠ .gave (.Write sp)) ∧
      ∀ sl ws d, SendInv asRef o sl ws d → ∀ ws', WritesOf asRef acts ws' →
        SendInv asRef o' sl (ws ++ ws') d := by
  unfold over.Over.next_command at h
  obtain ⟨⟨oc, u₁⟩, hn, h⟩ := bind_ok_inv h
  cases oc with
  | none =>
    obtain ⟨-, rfl, rfl⟩ := by simpa using Result.ok_injective h
    refine ⟨rfl, [.idle], .idle hn (.nil _), by simp, by simp [hctl, heldOp, control],
      fun sp h' => by simp [hout] at h', fun _ => by simp, fun sl ws d hinv ws' hw => ?_⟩
    rw [WritesOf.none (by simp) hw]
    simpa using hinv
  | some dc =>
    cases dc with
    | Write span =>
      obtain ⟨hg, rfl, rfl⟩ := by simpa using Result.ok_injective h
      refine ⟨rfl, [.gave (.Write span)], .gave hn (.nil _), by simp,
        by simp [hctl, heldOp, control], fun sp h' => ?_, fun h' => by simp at h',
        fun sl ws d hinv ws' hw => ?_⟩
      · simp only [Option.some.injEq] at h'
        subst h'
        exact ⟨by subst hg; rfl, rfl⟩
      cases hw with
      | write hr' hw' =>
        cases hw'
        · rename_i w
          unfold SendInv at hinv ⊢
          rw [hout] at hinv
          exact ⟨hctl, ws, sl, w, hr', rfl, hinv.1, by simp, by simp, hinv.2⟩
      | other hne _ => exact absurd rfl (hne _)
    | FinishWrite =>
      obtain ⟨-, rfl, rfl⟩ := by simpa using Result.ok_injective h
      refine ⟨rfl, [.gave .FinishWrite], .gave hn (.nil _), by simp, by simp [heldOp, control],
        fun sp h' => by simp [hout] at h', fun _ => by simp, fun sl ws d hinv ws' hw => ?_⟩
      rw [WritesOf.none (by simp) hw, List.append_nil]
      exact hinv.of_out_none hout hout
    | Close =>
      obtain ⟨-, rfl, rfl⟩ := by simpa using Result.ok_injective h
      refine ⟨rfl, [.gave .Close], .gave hn (.nil _), by simp, by simp [heldOp, control],
        fun sp h' => by simp [hout] at h', fun _ => by simp, fun sl ws d hinv ws' hw => ?_⟩
      rw [WritesOf.none (by simp) hw, List.append_nil]
      exact hinv.of_out_none hout hout
    | Abort =>
      obtain ⟨-, rfl, rfl⟩ := by simpa using Result.ok_injective h
      refine ⟨rfl, [.gave .Abort], .gave hn (.nil _), by simp, by simp [heldOp, control],
        fun sp h' => by simp [hout] at h', fun _ => by simp, fun sl ws d hinv ws' hw => ?_⟩
      rw [WritesOf.none (by simp) hw, List.append_nil]
      exact hinv.of_out_none hout hout

/-- What the loop `down` gives: the user's commands, in order, and the calls
the adapter made for them. Every CLOSE and ABORT is the one made for a held
control: the one held when the loop began, then those the user gave; the
control held at the end comes after them. -/
def DownPost (ip : InPlace P S N) (cs : Calls P S Unit T I C) (en : over.Ending N)
    (side : S → Side) (p₀ : P) (o : over.Over S B) (u : Q) (p : P)
    (r : over.Over S B × P × Q) : Prop :=
  ∀ log, Reached ip cs side (Ends en) p₀ p log →
  r.1.slot = o.slot ∧ ∃ ops acts,
    Reached ip cs side (Ends en) p₀ r.2.1 (log ++ tagged (side o.slot) ops) ∧
    Gives cm u acts r.2.2 ∧ (∀ a ∈ acts, (∃ c, a = .gave c) ∨ a = .idle) ∧
    (∀ op ∈ ops, (∃ t, op = .send t) ∨ op = .close ∨ op = .abort) ∧
    List.Sublist (ops.filter isControl ++ heldOp r.1.control)
      (heldOp o.control ++ acts.flatMap control) ∧
    (∃ ws', WritesOf asRef acts ws') ∧
    ∀ sl ws d, SendInv asRef o sl ws d → ∀ ws', WritesOf asRef acts ws' →
      ∃ d', SendInv asRef r.1 (sl ++ sent ops) (ws ++ ws') (d || d') ∧
        (d' = true → Refused ip cs side en p₀ o.slot log ops ∧
          (d = false → List.IsPrefix (sl ++ sent ops) (ws ++ ws').flatten))

theorem is_some_false {α : Type _} {x : Option α} (h : ¬ core.option.Option.is_some x = true) :
    x = none := by
  cases x with
  | none => rfl
  | some _ => simp [core.option.Option.is_some] at h

/-- The user's writes and controls down, in order, while the provider takes
them. A loop that is not going returns at once; one that is going reads a
held write's octets. -/
theorem down_loop_ok {side : S → Side} {p₀ : P} (now : fictionet_core.Time) :
    ∀ (o : over.Over S B) (p : P) (u : Q) (going : Bool) (r : over.Over S B × P × Q),
      over.Over.down_loop asRef cl ip cs cm o p now u going = ok r →
      (going = false → r = (o, p, u)) ∧
      (going = true → ∀ sp, o.out = some sp → ∃ w, Reads asRef sp w) ∧
      DownPost (asRef := asRef) (cm := cm) ip cs en side p₀ o u p r := by
  apply over.Over.down_loop.fixpoint_induct asRef cl ip cs cm now
    (fun f => ∀ o p u going r, f o p u going = ok r →
      (going = false → r = (o, p, u)) ∧
      (going = true → ∀ sp, o.out = some sp → ∃ w, Reads asRef sp w) ∧
      DownPost (asRef := asRef) (cm := cm) ip cs en side p₀ o u p r)
  · exact admissible4 _
  · intro f ih o p u going r h
    dsimp only at h
    split at h
    · rename_i hgo
      have notf : going = false → r = (o, p, u) := fun hf => absurd (hgo.symm.trans hf) (by simp)
      split at h
      · -- A write held: some of it SENT.
        obtain ⟨⟨going₁, o₁, p₁⟩, hws, h⟩ := bind_ok_inv h
        refine ⟨notf, fun _ sp hsp => write_some_reads hws hsp, fun log hr => ?_⟩
        obtain ⟨hslot₁, hctl₁, ops₁, hr₁, hops₁, -, hs₁⟩ := write_some_ok hr hws
        have hf₁ : ops₁.filter isControl = [] := by
          rw [List.filter_eq_nil_iff]
          intro op hop
          obtain ⟨t, rfl⟩ := hops₁ op hop
          simp [isControl]
        cases going₁ with
        | false =>
          -- The loop stops after this step.
          obtain rfl := (ih _ _ _ _ _ h).1 rfl
          refine ⟨hslot₁, ops₁, [], hr₁, .nil _, by simp, fun op hop => .inl (hops₁ op hop), ?_,
            ⟨[], .nil⟩, ?_⟩
          · simp only [hf₁, hctl₁, List.nil_append, List.flatMap_nil, List.append_nil]
            exact List.Sublist.refl _
          · intro sl ws d hinv ws' hw
            cases hw
            obtain ⟨d₁, hinv₁, hd₁⟩ := hs₁ sl ws d hinv
            refine ⟨d₁, by simpa using hinv₁, fun hd => ?_⟩
            obtain ⟨href, -, hpre⟩ := hd₁ hd
            exact ⟨href, fun hd0 => by simpa using hpre hd0⟩
        | true =>
          obtain ⟨hslot₂, ops₂, acts₂, hr₂, ha₂, hg₂, hops₂, hc₂, hw₂, hs₂⟩ :=
            (ih _ _ _ _ _ h).2.2 _ hr₁
          rw [hslot₁] at hr₂ hs₂
          refine ⟨hslot₂.trans hslot₁, ops₁ ++ ops₂, acts₂, ?_, ha₂, hg₂, ?_, ?_, hw₂, ?_⟩
          · simpa [tagged_append] using hr₂
          · intro op hop
            rcases List.mem_append.mp hop with hop | hop
            · exact .inl (hops₁ op hop)
            · exact hops₂ op hop
          · rw [hctl₁] at hc₂
            simpa [List.filter_append, hf₁] using hc₂
          · intro sl ws d hinv ws' hw
            obtain ⟨d₁, hinv₁, hd₁⟩ := hs₁ sl ws d hinv
            -- A write dropped stops the loop: this one was not.
            have hd₁f : d₁ = false := by
              cases d₁ with
              | false => rfl
              | true => exact absurd (hd₁ rfl).2.1 (by simp)
            subst hd₁f
            obtain ⟨d₂, hinv₂, hd₂⟩ := hs₂ _ _ _ hinv₁ ws' hw
            refine ⟨d₂, by simpa [List.append_assoc] using hinv₂, fun hd => ?_⟩
            obtain ⟨href, hpre⟩ := hd₂ hd
            exact ⟨href.shift, fun hd0 => by simpa [List.append_assoc] using hpre (by simpa using hd0)⟩
      · rename_i hns
        have hout : o.out = none := is_some_false hns
        have noread : going = true → ∀ sp, o.out = some sp → ∃ w, Reads asRef sp w := by
          intro _ sp hsp
          rw [hout] at hsp
          cases hsp
        split at h
        · -- A control held: called.
          obtain ⟨⟨going₁, o₁, p₁⟩, hcc, h⟩ := bind_ok_inv h
          refine ⟨notf, noread, fun log hr => ?_⟩
          obtain ⟨hslot₁, hout₁, -, ops₁, hr₁, hops₁, hsub₁, -⟩ := carry_control_ok hr hcc
          obtain ⟨hslot₂, ops₂, acts₂, hr₂, ha₂, hg₂, hops₂, hc₂, hw₂, hs₂⟩ :=
            (ih _ _ _ _ _ h).2.2 _ hr₁
          rw [hslot₁] at hr₂ hs₂
          have hf₁ : ops₁.filter isControl = ops₁ := by
            rw [List.filter_eq_self]
            intro op hop
            rcases hops₁ op hop with rfl | rfl <;> rfl
          have hs0 : sent ops₁ = [] := by
            simp only [sent, List.flatMap_eq_nil_iff]
            intro op hop
            rcases hops₁ op hop with rfl | rfl <;> rfl
          refine ⟨hslot₂.trans hslot₁, ops₁ ++ ops₂, acts₂, ?_, ha₂, hg₂, ?_, ?_, hw₂, ?_⟩
          · simpa [tagged_append] using hr₂
          · intro op hop
            rcases List.mem_append.mp hop with hop | hop
            · exact .inr (hops₁ op hop)
            · exact hops₂ op hop
          · rw [List.filter_append, hf₁, List.append_assoc]
            have h₃ := hsub₁.append (List.Sublist.refl (acts₂.flatMap control))
            rw [List.append_assoc] at h₃
            exact ((List.Sublist.refl ops₁).append hc₂).trans h₃
          · intro sl ws d hinv ws' hw
            obtain ⟨d₂, hinv₂, hd₂⟩ := hs₂ sl ws d (hinv.of_out_none hout (hout₁.trans hout)) ws' hw
            refine ⟨d₂, by simpa [hs0] using hinv₂, fun hd => ⟨(hd₂ hd).1.shift, fun hd0 => ?_⟩⟩
            simpa [hs0] using (hd₂ hd).2 hd0
        · -- Nothing held: the user's next command.
          rename_i hnc'
          have hctl : o.control = none := is_some_false hnc'
          obtain ⟨⟨going₁, o₁, u₁⟩, hnc, h⟩ := bind_ok_inv h
          refine ⟨notf, noread, fun log hr => ?_⟩
          obtain ⟨hslot₁, acts₁, ha₁, hg₁, hheld₁, hwr₁, hnw₁, hs₁⟩ :=
            next_command_ok hout hctl hnc
          have ihh := ih _ _ _ _ _ h
          obtain ⟨hslot₂, ops₂, acts₂, hr₂, ha₂, hg₂, hops₂, hc₂, ⟨ws₂, hw₂⟩, hs₂⟩ := ihh.2.2 _ hr
          rw [hslot₁] at hr₂ hs₂
          refine ⟨hslot₂.trans hslot₁, ops₂, acts₁ ++ acts₂, hr₂, ha₁.append ha₂, ?_, hops₂, ?_, ?_,
            ?_⟩
          · intro a ha
            rcases List.mem_append.mp ha with ha | ha
            · exact hg₁ a ha
            · exact hg₂ a ha
          · rw [hctl, List.flatMap_append, ← hheld₁]
            simpa [heldOp] using hc₂
          · -- The write the user gave, if any, is read by the loop's next step.
            cases hO : o₁.out with
            | none => exact ⟨ws₂, by simpa using (WritesOf.of_none (hnw₁ hO)).append hw₂⟩
            | some sp =>
              obtain ⟨hg1, hacts⟩ := hwr₁ sp hO
              obtain ⟨w, hw⟩ := ihh.2.1 hg1 sp hO
              exact ⟨w :: ws₂, by rw [hacts]; exact .write hw hw₂⟩
          · intro sl ws d hinv ws' hw
            obtain ⟨x, y, rfl, hx, hy⟩ := WritesOf.append_inv hw
            obtain ⟨d₂, hinv₂, hd₂⟩ := hs₂ _ _ _ (hs₁ sl ws d hinv x hx) y hy
            refine ⟨d₂, by simpa [List.append_assoc] using hinv₂, fun hd => ⟨(hd₂ hd).1, fun hd0 => ?_⟩⟩
            simpa [List.append_assoc] using (hd₂ hd).2 hd0
    · rename_i hng
      cases Result.ok_injective h
      refine ⟨fun _ => rfl, fun hg => absurd hg hng, fun log hr => ?_⟩
      refine ⟨rfl, [], [], by simpa using hr, .nil _, by simp, by simp, by simp, ⟨[], .nil⟩,
        fun sl ws d hinv ws' hw => ⟨false, ?_, by simp⟩⟩
      cases hw
      simpa using hinv

/-- What the loop `down` does with a held write or control: unless the
provider answered its call with something other than `Waits`, it is kept as
it was. -/
theorem down_keeps {side : S → Side} {p₀ : P} (now : fictionet_core.Time)
    {o : over.Over S B} {u : Q} {p : P} {r : over.Over S B × P × Q}
    (h : over.Over.down_loop asRef cl ip cs cm o p now u true = ok r)
    {log : List (Side × Op)} (hr : Reached ip cs side (Ends en) p₀ p log) :
    ∃ ops, Reached ip cs side (Ends en) p₀ r.2.1 (log ++ tagged (side o.slot) ops) ∧
      (∀ rest, Held asRef o rest → rest ≠ [] →
        (r.1.out = o.out ∧ r.1.done = o.done ∧ r.1.control = o.control) ∨
        Answered ip cs side en p₀ o.slot log ops IsSend) ∧
      (∀ c, o.out = none → o.control = some c →
        (r.1.out = o.out ∧ r.1.done = o.done ∧ r.1.control = o.control) ∨
        Answered ip cs side en p₀ o.slot log ops (· = controlCall c)) := by
  have hall := (down_loop_ok (asRef := asRef) (cm := cm) (en := en)
    (side := side) (p₀ := p₀) now o p u true r h).2.2 log hr
  obtain ⟨-, opsA, _, hrA, -⟩ := hall
  rw [over.Over.down_loop.eq_1, ite_eq_left rfl] at h
  dsimp only at h
  -- The loop after its first step.
  have stop : ∀ {o₁ : over.Over S B} {p₁ : P},
      over.Over.down_loop asRef cl ip cs cm o₁ p₁ now u false = ok r → r = (o₁, p₁, u) := by
    intro o₁ p₁ h'
    rw [over.Over.down_loop.eq_1, ite_eq_right Bool.false_ne_true] at h'
    exact (Result.ok_injective h').symm
  split at h
  · -- A write held.
    rename_i hsome
    obtain ⟨⟨going₁, o₁, p₁⟩, hws, h⟩ := bind_ok_inv h
    obtain ⟨hslot₁, hctl₁, ops₁, hr₁, -, hk₁, -⟩ := write_some_ok hr hws
    obtain ⟨-, ops₂, _, hr₂, -⟩ :=
      (down_loop_ok (asRef := asRef) (cm := cm) (en := en) (side := side)
        (p₀ := p₀) now _ _ _ _ _ h).2.2 _ hr₁
    refine ⟨ops₁ ++ ops₂, ?_, fun rest hrest hne => ?_, fun c hout _ => ?_⟩
    · rw [hslot₁] at hr₂
      simpa [tagged_append] using hr₂
    · rcases hk₁ rest hrest hne with ⟨rfl, hout₁, hdone₁, rfl⟩ | hans
      · rw [stop h]
        exact .inl ⟨hout₁, hdone₁, hctl₁⟩
      · exact .inr (hans.extend ops₂)
    · simp [hout, core.option.Option.is_some] at hsome
  · rename_i hns
    have hout : o.out = none := is_some_false hns
    have nowrite : ∀ rest, Held asRef o rest → rest ≠ [] → False := by
      intro rest hrest hne
      unfold Held at hrest
      rw [hout] at hrest
      exact hne hrest
    split at h
    · -- A control held.
      obtain ⟨⟨going₁, o₁, p₁⟩, hcc, h⟩ := bind_ok_inv h
      obtain ⟨hslot₁, hout₁, hdone₁, ops₁, hr₁, -, -, hk₁⟩ := carry_control_ok hr hcc
      obtain ⟨-, ops₂, _, hr₂, -⟩ :=
        (down_loop_ok (asRef := asRef) (cm := cm) (en := en) (side := side)
          (p₀ := p₀) now _ _ _ _ _ h).2.2 _ hr₁
      rw [hslot₁] at hr₂
      refine ⟨ops₁ ++ ops₂, by simpa [tagged_append] using hr₂,
        fun rest hrest hne => (nowrite rest hrest hne).elim, fun c _ hc => ?_⟩
      rcases hk₁ c hc with ⟨rfl, hctl₁, rfl⟩ | hans
      · rw [stop h]
        exact .inl ⟨hout₁, hdone₁, hctl₁⟩
      · exact .inr (hans.extend ops₂)
    · -- Nothing held.
      rename_i hnc
      have hctl : o.control = none := is_some_false hnc
      refine ⟨opsA, hrA, fun rest hrest hne => (nowrite rest hrest hne).elim, fun c _ hc => ?_⟩
      rw [hctl] at hc
      cases hc

end Down

end Streams.Over
