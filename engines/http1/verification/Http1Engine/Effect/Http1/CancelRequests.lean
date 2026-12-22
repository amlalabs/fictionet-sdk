module
public import Http1Engine.Effect.Http1.Send
import all FictionetCore.Groups.queue_Queue_impl_len
import all FictionetEngineHttp1.Groups.rules_Http1_cancel_requests_loop
@[expose] public section

/-! # Effect lemma for `rules.Http1.cancel_requests` and `cancel_requests_loop` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (Ok ok_eq_ok queue_len_eq)

namespace Http1EngineRuns

set_option autoImplicit false

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-- Pure `front` filter in `rules.Http1.cancel_requests`. -/
def cancelFront (front : Option (Wire B)) : Option (Wire B) :=
  match front with
  | none => none
  | some (.Octets _ _) => none
  | some .Finish => some .Finish
  | some .Close => some .Close

/-- Exact run relation of `rules.Http1.cancel_requests`. -/
inductive CancelRequestsRun (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) : Prop where
  | popped (s1 : Http1 B H K C HEAD LINES PENDING USER WIRE)
      (hloop : rules.Http1.cancel_requests_loop aR aM cB hH kK cC
        { s with front := cancelFront s.front } s.wire.len = ok s1)
      (hfront : s1.front = none) (o3 : Option (Wire B))
      (q : fictionet_core.queue.Queue (Wire B) WIRE)
      (hpop : fictionet_core.queue.Queue.pop s1.wire = ok (o3, q))
      (hs' : s' = { s1 with wire := q, front := o3, wire_octets := 0#usize })
  | kept (s1 : Http1 B H K C HEAD LINES PENDING USER WIRE)
      (hloop : rules.Http1.cancel_requests_loop aR aM cB hH kK cC
        { s with front := cancelFront s.front } s.wire.len = ok s1)
      (hfront : s1.front ≠ none)
      (hs' : s' = { s1 with wire_octets := 0#usize })

private theorem cancel_requests_unfold_eq (s : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    rules.Http1.cancel_requests aR aM cB hH kK cC s = (do
      let self1 ← rules.Http1.cancel_requests_loop aR aM cB hH kK cC
        { s with front := cancelFront s.front } s.wire.len
      if core.option.Option.is_none self1.front then
        let (o3, q) ← fictionet_core.queue.Queue.pop self1.wire
        ok { self1 with wire := q, front := o3, wire_octets := 0#usize }
      else
        ok { self1 with wire_octets := 0#usize }) := by
  unfold rules.Http1.cancel_requests core.option.Option.take cancelFront
  cases s.front with
  | none => simp [queue_len_eq]
  | some w => cases w <;> simp [queue_len_eq]

/-- Two-way effect lemma for `rules.Http1.cancel_requests`. -/
theorem cancel_requests_iff (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    rules.Http1.cancel_requests aR aM cB hH kK cC s = ok s' ↔
      CancelRequestsRun aR aM cB hH kK cC s s' := by
  rw [cancel_requests_unfold_eq]
  constructor
  · intro h
    ok_simp h
    obtain ⟨s1, hloop, h⟩ := h
    split at h
    · rename_i hnf
      have hfront : s1.front = none := by
        cases e : s1.front <;> simp [e, core.option.Option.is_none] at hnf; rfl
      ok_simp h
      obtain ⟨o3, h⟩ := h
      obtain ⟨q, hpop, hs'⟩ := h
      exact .popped s1 hloop hfront o3 q hpop hs'.symm
    · rename_i hnf
      have hfront : s1.front ≠ none := by
        intro hc; simp [hc, core.option.Option.is_none] at hnf
      exact .kept s1 hloop hfront (ok_eq_ok.mp h).symm
  · intro h
    cases h with
    | popped s1 hloop hfront o3 q hpop hs' =>
      rw [hloop]; simp only [bind_ok, hfront, core.option.Option.is_none, Option.isNone_none, ↓reduceIte]
      rw [hpop]; simp [hs']
    | kept s1 hloop hfront hs' =>
      have hnf : core.option.Option.is_none s1.front = false := by
        cases e : s1.front with
        | none => exact absurd e hfront
        | some _ => rfl
      rw [hloop]; simp only [bind_ok, hnf, Bool.false_eq_true, ↓reduceIte, hs']

theorem cancel_requests_loop_core :
    ∀ (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (left : Usize),
      Ok (rules.Http1.cancel_requests_loop aR aM cB hH kK cC s left) fun s' =>
        SameCore s s' ∧ s'.user = s.user := by
  apply rules.Http1.cancel_requests_loop.fixpoint_induct aR aM cB hH kK cC
    (motive := fun f => ∀ s left, Ok (f s left) fun s' => SameCore s s' ∧ s'.user = s.user)
  · exact Ok.admissible2 (fun s _ s' => SameCore s s' ∧ s'.user = s.user)
  · intro f ih s left s' h
    dsimp only at h
    split at h
    · ok_simp h
      obtain ⟨o, h⟩ := h
      obtain ⟨q, -, h⟩ := h
      obtain ⟨s1, h1, h⟩ := h
      obtain ⟨l1, -, h⟩ := h
      have hsc1 : SameCore s s1 ∧ s1.user = s.user := by
        split at h1
        · ok_simp h1; subst h1; exact ⟨SameCore.of_rfl, rfl⟩
        · split at h1
          · ok_simp h1; subst h1; exact ⟨SameCore.of_rfl, rfl⟩
          all_goals
            obtain ⟨sc, hu⟩ := send_core aR aM cB hH kK cC { s with wire := q } _ s1 h1
            exact ⟨{ server := sc.server, config := sc.config, rules := sc.rules, read := sc.read,
                     write := sc.write, connection := sc.connection, decoder := sc.decoder,
                     reading := sc.reading, segment := sc.segment, carry := sc.carry,
                     below := sc.below, exchanges := sc.exchanges,
                     oldest := sc.oldest, handoff := sc.handoff }, hu⟩
      obtain ⟨hsc2, hu2⟩ := ih s1 l1 s' h
      exact ⟨hsc1.1.trans hsc2, hu2.trans hsc1.2⟩
    · ok_simp h; subst h; exact ⟨SameCore.of_rfl, rfl⟩

theorem cancel_requests_core (s : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    Ok (rules.Http1.cancel_requests aR aM cB hH kK cC s) fun s' =>
      SameCore s s' ∧ s'.user = s.user := by
  intro s' h
  cases (cancel_requests_iff aR aM cB hH kK cC s s').mp h with
  | popped s1 hloop _ _ _ _ hs' | kept s1 hloop _ hs' =>
    obtain ⟨hsc1, hu1⟩ := cancel_requests_loop_core aR aM cB hH kK cC _ _ s1 hloop
    subst hs'
    exact ⟨{ server := hsc1.server, config := hsc1.config, rules := hsc1.rules, read := hsc1.read,
             write := hsc1.write, connection := hsc1.connection, decoder := hsc1.decoder,
             reading := hsc1.reading, segment := hsc1.segment, carry := hsc1.carry,
             below := hsc1.below, exchanges := hsc1.exchanges,
             oldest := hsc1.oldest, handoff := hsc1.handoff }, hu1⟩

end Http1EngineRuns
