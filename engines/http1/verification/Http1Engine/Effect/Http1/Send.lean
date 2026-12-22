module
public import Http1Engine.Effect.Http1.Shared
import all FictionetEngineHttp1.Groups.rules_Http1_send
@[expose] public section

/-! # Effect lemma for `rules.Http1.send` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (Ok ok_eq_ok)

namespace Http1EngineRuns

set_option autoImplicit false

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-- Exact run relation of `rules.Http1.send`. -/
inductive SendRun (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) (w : Wire B) : Prop where
  | front (hfront : s.front = none) (hempty : fictionet_core.queue.Queue.is_empty s.wire = ok true)
      (hs' : s' = { s with front := some w })
  | queued (b1 : Bool) (hempty : fictionet_core.queue.Queue.is_empty s.wire = ok b1)
      (hnot : (core.option.Option.is_none s.front && b1) = false)
      (q : fictionet_core.queue.Queue (Wire B) WIRE)
      (hpush : fictionet_core.queue.Queue.push s.wire w = ok (.Ok (), q))
      (hs' : s' = { s with wire := q })
  | overrun (b1 : Bool) (hempty : fictionet_core.queue.Queue.is_empty s.wire = ok b1)
      (hnot : (core.option.Option.is_none s.front && b1) = false)
      (w' : Wire B) (q : fictionet_core.queue.Queue (Wire B) WIRE)
      (hpush : fictionet_core.queue.Queue.push s.wire w = ok (.Err w', q))
      (hs' : s' = { s with wire := q, overrun := true })

/-- Two-way effect lemma for `rules.Http1.send`. -/
theorem send_iff (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) (w : Wire B) :
    rules.Http1.send aR aM cB hH kK cC s w = ok s' ↔ SendRun s s' w := by
  unfold rules.Http1.send
  constructor
  · intro h
    ok_simp h
    obtain ⟨b1, hb1, h⟩ := h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, core.option.Option.is_none] at hc
      have hf : s.front = none := by cases e : s.front <;> simp [e] at hc; rfl
      have hb1t : b1 = true := hc.2
      subst hb1t
      exact .front hf hb1 (ok_eq_ok.mp h).symm
    · rename_i hc
      have hnot : (core.option.Option.is_none s.front && b1) = false := by simpa using hc
      ok_simp h
      obtain ⟨r, h⟩ := h
      obtain ⟨q, hpush, h⟩ := h
      cases r with
      | Ok u => cases u; exact .queued b1 hb1 hnot q hpush (ok_eq_ok.mp h).symm
      | Err w' => exact .overrun b1 hb1 hnot w' q hpush (ok_eq_ok.mp h).symm
  · intro h
    cases h with
    | front hfront hempty hs' => simp [hfront, core.option.Option.is_none, hempty, hs']
    | queued b1 hempty hnot q hpush hs' =>
      rw [hempty]; simp only [bind_ok]; rw [hnot]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hpush]; simp [hs']
    | overrun b1 hempty hnot w' q hpush hs' =>
      rw [hempty]; simp only [bind_ok]; rw [hnot]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hpush]; simp [hs']

theorem send_core (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (w : Wire B) :
    Ok (rules.Http1.send aR aM cB hH kK cC s w) fun s' => SameCore s s' ∧ s'.user = s.user := by
  intro s' h
  cases (send_iff aR aM cB hH kK cC s s' w).mp h with
  | front _ _ hs' | queued _ _ _ _ _ hs' | overrun _ _ _ _ _ _ hs' =>
    subst hs'; exact ⟨SameCore.of_rfl, rfl⟩

end Http1EngineRuns
