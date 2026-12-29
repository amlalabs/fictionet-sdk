import Http1DecoderBody
import Http1Engine.Effect.Http1.RetryOfferAdvance

open Aeneas Aeneas.Std Result fictionet_proto_http1
open Http1EngineLengthBody (Ok bind_eq_ok ok_eq_ok)
open Http1Bridge http1.lines

set_option autoImplicit false

namespace Http1EnginePorts.Offer

variable {H L : Usize} {bd : Bounds} {s t : Scanner} {rs rt : Array Row L} {f : Found}

private theorem judge {bytes e} (scan : Scan H bd s rs)
    (run : s.judge bytes bd e = ok (f, t)) : Scan H bd t rs := by
  unfold Scanner.judge at run
  split at run
  · obtain ⟨_, _, run⟩ := bind_eq_ok.mp run
    simp only [lift, bind_ok] at run
    obtain ⟨_, word, run⟩ := bind_eq_ok.mp run
    obtain ⟨_, _, run⟩ := bind_eq_ok.mp run
    obtain ⟨o, _, run⟩ := bind_eq_ok.mp run
    cases o <;> cases ok_eq_ok.mp run <;> rw [words word] <;> exact { scan with }
  · invert run <;> cases ok_eq_ok.mp run <;> exact scan

private theorem loop (bytes : Slice U8) (lim : Limits H bd) :
    ∀ (s : Scanner) (rs : Array Row L) (f : Found) (go : Bool),
      Ok (s.lines_loop bytes rs bd f go) (fun out =>
        (if go then Scan H bd s rs else After H bd f s rs) → After H bd out.2.2 out.1 out.2.1) := by
  let keeps := fun (s : Scanner) (rs : Array Row L) (f : Found) (go : Bool)
      (out : Scanner × Array Row L × Found) =>
    (if go then Scan H bd s rs else After H bd f s rs) → After H bd out.2.2 out.1 out.2.1
  apply Scanner.lines_loop.fixpoint_induct bytes bd
    (motive := fun fn => ∀ s rs f go, Ok (fn s rs f go) (keeps s rs f go))
  · apply Lean.Order.admissible_pi
    intro a
    exact Lean.Order.admissible_apply (fun a (fn : Array Row L → Found → Bool → Result (Scanner × Array Row L × Found)) =>
      ∀ rs f go, Ok (fn rs f go) (keeps a rs f go)) a (Ok.admissible3 _)
  · intro fn ih a rows found go out run held
    cases go with
    | false =>
      rw [← ok_eq_ok.mp run]
      exact held
    | true =>
      change Scan H bd a rows at held
      simp only [↓reduceIte, Scanner.settled, bind_ok] at run
      obtain ⟨e, win, run⟩ := bind_eq_ok.mp run
      split at run
      · obtain ⟨⟨b, t⟩, step, run⟩ := bind_eq_ok.mp run
        exact ih t rows b false out run (judge held step).after
      · obtain ⟨cap, first⟩ := window lim held win
        refine (bind_eq_ok.mp run).elim fun out step => ?_
        obtain ⟨b, t, rs⟩ := out
        obtain ⟨step, run⟩ := step
        have h := advance lim held (by scalar_tac) cap first step
        cases b
        · exact ih t rs .More true out run (h.2 rfl)
        all_goals exact ih t rs _ false out run h

theorem lines {bytes} (lim : Limits H bd) (scan : Scan H bd s rs)
    (run : s.lines bytes rs bd = ok (f, t, rt)) : After H bd f t rt := by
  unfold Scanner.lines at run
  refine (bind_eq_ok.mp run).elim fun result rest => ?_
  obtain ⟨ran, run⟩ := rest
  obtain ⟨a, rows, out⟩ := result
  have h : After H bd out a rows := loop bytes lim _ _ _ true _ ran scan
  cases out <;> simp only [lift, bind_ok] at run
  all_goals try cases ok_eq_ok.mp run; exact h
  simp only [uncurry_apply_pair] at run
  split at run
  · obtain ⟨w, word, run⟩ := bind_eq_ok.mp run
    have same : w.count = a.count := by rw [words word]
    invert run <;> cases ok_eq_ok.mp run <;> exact ⟨by rw [same]; exact h.1, by simp⟩
  · invert run <;> cases ok_eq_ok.mp run <;> exact ⟨h.1, by simp⟩

end Http1EnginePorts.Offer
