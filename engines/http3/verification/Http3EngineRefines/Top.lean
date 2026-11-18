import Http3EngineRefines.Allocation
import Http3EngineRefines.Early
import Http3EngineRefines.Prefix

/-! # Construction, draining, and the spec's `Step`

`starts`: the constructor refuses only configurations that break
`ConfigValid`, and otherwise builds an engine related to the spec's
initial state. `pop_lower_refines` and `pop_upper_refines`: each pull of a
command or a notification is the spec's `drain` of one item, and gives
that item. `step_of_core`: a core step of a live, ready connection to a
related state is a step of the spec's `Step` relation (the spec's
closure notifications add nothing to a related state). -/

open Aeneas Aeneas.Std Result
open TableProofs (Distinct)
open fictionet_engine_http3 (Http3)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

namespace Http3EngineRefines

variable {ROWS LOWER UPPER : Usize} {c : Http3Engine.Config} {s : Engine ROWS LOWER UPPER}
  {a : Http3Engine.Connection}

/-- A core step of a live connection that is ready for the event, to a
state related to the engine after it, is a step of `Step`. -/
theorem step_of_core {s' : Engine ROWS LOWER UPPER} {a' : Http3Engine.Connection}
    {e : Http3Engine.Event} (closed : a.closed = false) (ready : Http3Engine.InputReady c a e)
    (core : Http3Engine.CoreStep c a e a') (rel : Rel c s' a') : Http3Engine.Step c a e a' :=
  Or.inl ⟨closed, ready, a', a', .core a' core, Or.inl rfl, (closeNotifications_rel rel a).symm⟩

/-- The scalar parts of `ConfigValid`, as the engine checks them. -/
def configScalars (cfg : fictionet_engine_http3.Config) : Bool :=
  (decide (3 ≤ cfg.max_unidirectional.val) && decide (1024 ≤ cfg.unidirectional_credit.val) &&
    (decide (role cfg.role = .client) ||
      (decide (100 ≤ cfg.max_bidirectional.val) && decide (0 < cfg.bidirectional_credit.val))) &&
    decide (0 < cfg.push_wait.val) && decide (0 < cfg.idle_timeout.val) &&
    decide (0 < cfg.maximum_remembered_pushes.val) && decide (0 < cfg.maximum_unknown_bytes.val))

theorem config_ok_spec (cfg : fictionet_engine_http3.Config) :
    Http3.config_ok ROWS LOWER UPPER cfg = ok (configScalars cfg) := by
  unfold Http3.config_ok Http3.server_ok configScalars
  rw [client_spec]
  cases hr : cfg.role <;>
    simp [role, u64_le, u64_lt, Bool.and_assoc]

theorem not_valid (cfg : fictionet_engine_http3.Config) (hc : ConfigRel cfg c)
    (hf : configScalars cfg = false) : ¬ Http3Engine.ConfigValid c := by
  rintro ⟨_, _, h3, h1024, hserver, _, hpush, hidle, hrem, hunk, _, _⟩
  rw [hc.maxUnidirectional] at h3
  rw [hc.unidirectionalCredit] at h1024
  rw [hc.pushWait] at hpush
  rw [hc.idleTimeout] at hidle
  rw [hc.rememberedPushes] at hrem
  rw [hc.unknownBytes] at hunk
  have hs : role cfg.role = .client ∨ (100 ≤ cfg.max_bidirectional.val ∧ 0 < cfg.bidirectional_credit.val) := by
    cases hr : role cfg.role with
    | client => exact Or.inl rfl
    | server =>
      have := hserver (by rw [hc.role, hr])
      rw [hc.maxBidirectional, hc.bidirectionalCredit] at this
      exact Or.inr this
  simp only [configScalars, Bool.and_eq_false_iff, decide_eq_false_iff_not, Bool.or_eq_false_iff] at hf
  rcases hs with hs | hs <;> simp_all

/-- Construction: an engine related to the spec's initial state, or a
refusal of a configuration that breaks `ConfigValid`. -/
theorem starts (cfg : fictionet_engine_http3.Config) (setup : fictionet_engine_http3.Setup)
    (n : Http3Engine.Negotiated) (hc : ConfigRel cfg c)
    (hn : n.earlyAttempted = setup.early_attempted ∧ n.earlyAccepted = setup.early_accepted) :
    ∃ result, Http3.new ROWS LOWER UPPER cfg setup = ok result ∧ match result with
      | some s => Rel c s (Http3Engine.initial c n)
      | none => ¬ Http3Engine.ConfigValid c := by
  unfold Http3.new
  rw [config_ok_spec]
  cases hok : configScalars cfg with
  | false => exact ⟨none, by simp, not_valid cfg hc hok⟩
  | true =>
    obtain ⟨t, ht, htv⟩ := TableProofs.new_spec U64 fictionet_engine_http3.Row ROWS
    obtain ⟨d, hd, hdh⟩ := Http3DequeProofs.new_spec fictionet_engine_http3.Lower LOWER
    obtain ⟨q, hq, hqh⟩ := QueueProofs.new_spec fictionet_engine_http3.Upper UPPER
    refine ⟨_, by simp only [↓reduceIte, client_spec, ht, hd, hq, bind_ok]; rfl, ?_⟩
    exact {
      config := hc
      closed := rfl
      restart := rfl
      early := by
        simp only [Http3Engine.initial, hn.1, hn.2, hc.role]
        cases cfg.role <;> simp [role]
      now := rfl
      lastActivity := rfl
      epoch := rfl
      opening := rfl
      applicationBidi := rfl
      applicationUni := rfl
      availableBidi := rfl
      availableUni := rfl
      ticket := rfl
      localControl := rfl
      localEncoder := rfl
      localDecoder := rfl
      peerControl := rfl
      peerEncoder := rfl
      peerDecoder := rfl
      originUsable := rfl
      unknownBytes := rfl
      lowerHeld := ⟨[], hdh, rfl⟩
      upperHeld := ⟨[], hqh, rfl⟩
      distinct := by rw [htv]; exact distinct_replicate _
      streams := fun id => by rw [htv, lookup_replicate]; rfl
      streamIds := by rw [htv, keysOf_replicate]; exact List.Perm.refl _
      peerBidi := rfl
      peerUni := rfl
      messages := rfl
      pushIds := rfl
      pushes := fun _ => rfl
      sentGoaway := rfl
      peerGoaway := rfl
      deferred := rfl
      feedback := rfl
      reported := le_refl _
      barriers := fun _ out hout => by simp [Http3Engine.initial] at hout
      clientRequests := fun _ _ hs => by simp [Http3Engine.initial] at hs
      requestsOpen := fun _ _ hs => by simp [Http3Engine.initial] at hs }

theorem startup_output_spec (c : Http3Engine.Config) (x : fictionet_engine_http3.Lower) :
    ∃ b, fictionet_engine_http3.startup_output x = ok b ∧ (b = true ↔ Http3Engine.StartupOutput (lower c x)) := by
  cases x <;> exact ⟨_, rfl, by simp [lower, Http3Engine.StartupOutput]⟩

/-- A pull of a provider command is the spec's drain of one command. -/
theorem pop_lower_refines (h : Rel c s a) :
    ∃ o s', Http3.pop_lower s = ok (o, s') ∧ (o = none → s' = s) ∧
      ∀ x, o = some x → a.lower.head? = some (lower c x) ∧
        Http3Engine.Step c a (.drain 1 0) { a with lower := a.lower.drop 1, upper := a.upper.drop 0 } ∧
        Rel c s' { a with lower := a.lower.drop 1, upper := a.upper.drop 0 } := by
  obtain ⟨xs, hxs, hxa, _⟩ := lower_length h
  unfold Http3.pop_lower
  rw [queued_spec s.lower xs hxs]
  simp only [bind_ok]
  cases xs with
  | nil => exact ⟨none, s, by simp, fun _ => rfl, (fun _ e => by cases e)⟩
  | cons x rest =>
    obtain ⟨b, hb, hbv⟩ := startup_output_spec c x
    simp only [show ((0#usize : Usize).val) = 0 from rfl, List.getElem?_cons_zero]
    simp only [hb, holds_some_spec, bind_ok]
    split
    · rename_i hc
      obtain ⟨d, hd, hdh⟩ := Http3DequeProofs.pop_front_spec s.lower (x :: rest) hxs
      refine ⟨some x, { s with lower := d }, by simp [hd], (fun e => by cases e), ?_⟩
      intro y hy
      simp only [Option.some.injEq] at hy
      subst hy
      have rel : Rel c { s with lower := d } { a with lower := a.lower.drop 1, upper := a.upper.drop 0 } :=
        { h with
          lowerHeld := ⟨rest, hdh, by simp [hxa]⟩
          upperHeld := by obtain ⟨ys, hy, hya⟩ := h.upperHeld; exact ⟨ys, hy, by simp [hya]⟩
          barriers := fun hr out hout => h.barriers hr out (by
            simp only [hxa, List.map_cons, List.drop_one, List.tail_cons] at hout
            simp [hxa, hout]) }
      refine ⟨by simp [hxa], Or.inr ⟨1, 0, rfl, by simp [hxa], by simp, ?_, rfl⟩, rel⟩
      intro hcl hlc out hout
      simp only [hxa, List.map_cons, List.take_one, List.head?_cons, Option.toList_some,
        List.mem_singleton] at hout
      subst hout
      simp only [Bool.or_eq_true] at hc
      rcases hc with (hc | hc) | hc
      · rw [h.closed] at hcl; rw [hcl] at hc; cases hc
      · rw [h.localControl] at hlc; cases hs : s.local_control <;> simp_all
      · exact hbv.mp hc
    · exact ⟨none, s, rfl, fun _ => rfl, (fun _ e => by cases e)⟩

theorem pop_upper_refines (h : Rel c s a) :
    ∃ o s', Http3.pop_upper s = ok (o, s') ∧ (o = none → s' = s) ∧
      ∀ x, o = some x → a.upper.head? = some (upper x) ∧
        Http3Engine.Step c a (.drain 0 1) { a with lower := a.lower.drop 0, upper := a.upper.drop 1 } ∧
        Rel c s' { a with lower := a.lower.drop 0, upper := a.upper.drop 1 } := by
  obtain ⟨ys, hys, hya, _⟩ := upper_length h
  unfold Http3.pop_upper
  cases ys with
  | nil =>
    have hz : s.upper.len = 0#usize := by have := hys.1; simp at this; scalar_tac
    have hpop : fictionet_core.queue.Queue.pop s.upper = ok (none, s.upper) := by
      unfold fictionet_core.queue.Queue.pop; simp [hz]
    exact ⟨none, s, by rw [hpop]; simp, fun _ => rfl, (fun _ e => by cases e)⟩
  | cons y rest =>
    obtain ⟨q, hq, hqh⟩ := QueueProofs.pop_spec s.upper (y :: rest) hys
    simp only [hq, bind_ok, List.head?_cons, List.tail_cons] at hqh ⊢
    refine ⟨some y, { s with upper := q }, rfl, (fun e => by cases e), ?_⟩
    intro x hx
    simp only [Option.some.injEq] at hx
    subst hx
    have rel : Rel c { s with upper := q } { a with lower := a.lower.drop 0, upper := a.upper.drop 1 } :=
      { h with
        lowerHeld := by obtain ⟨xs, hx, hxa⟩ := h.lowerHeld; exact ⟨xs, hx, by simp [hxa]⟩
        upperHeld := ⟨rest, hqh, by simp [hya]⟩
        barriers := fun hr out hout => h.barriers hr out (by simpa using hout) }
    exact ⟨by simp [hya], Or.inr ⟨0, 1, rfl, by simp, by simp [hya], by simp, rfl⟩, rel⟩

end Http3EngineRefines
