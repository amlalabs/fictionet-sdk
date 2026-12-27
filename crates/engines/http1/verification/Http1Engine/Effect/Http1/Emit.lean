module
public import Http1Engine.Effect.Http1.Shared
import all FictionetEngineHttp1.Groups.rules_Http1_emit
@[expose] public section

/-! # Effect lemma for `rules.Http1.emit` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (Ok Pushed ok_eq_ok push_ok)

namespace Http1EngineRuns

set_option autoImplicit false

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-- Pure `octets` count computed by `rules.Http1.emit`. -/
def emitOctets (ev : Event B) : Result Usize :=
  match ev with
  | Event.Content _ bytes => fictionet_core.byte_stream.octets.Octets.len aR bytes
  | _ => ok 0#usize

/-- Pure `parks` flag computed by `rules.Http1.emit`. -/
def emitParks : Event B → Bool
  | Event.RequestHead _ => true
  | Event.ResponseHead _ _ _ => true
  | Event.Interim _ _ _ => true
  | Event.EndMessage _ trailers => trailers != 0#usize
  | _ => false

/-- Exact run relation of `rules.Http1.emit`. -/
inductive EmitRun (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) (ev : Event B) : Prop where
  | parked (octets : Usize) (hoct : emitOctets aR ev = ok octets)
      (q : fictionet_core.queue.Queue (Event B) USER)
      (hpush : fictionet_core.queue.Queue.push s.user ev = ok (.Ok (), q))
      (i : Usize) (hi : s.user_octets + octets = ok i)
      (hparks : emitParks ev = true)
      (i1 : Usize) (hi1 : s.parked + 1#usize = ok i1)
      (hs' : s' = { s with user := q, user_octets := i, parked := i1 })
  | unparked (octets : Usize) (hoct : emitOctets aR ev = ok octets)
      (q : fictionet_core.queue.Queue (Event B) USER)
      (hpush : fictionet_core.queue.Queue.push s.user ev = ok (.Ok (), q))
      (i : Usize) (hi : s.user_octets + octets = ok i)
      (hparks : emitParks ev = false)
      (hs' : s' = { s with user := q, user_octets := i })
  | overrun (octets : Usize) (hoct : emitOctets aR ev = ok octets)
      (ev' : Event B) (q : fictionet_core.queue.Queue (Event B) USER)
      (hpush : fictionet_core.queue.Queue.push s.user ev = ok (.Err ev', q))
      (hs' : s' = { s with user := q, overrun := true })

private theorem emit_unfold_eq (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (ev : Event B) :
    rules.Http1.emit aR aM cB hH kK cC s ev = (do
      let octets ← emitOctets aR ev
      let parks := emitParks ev
      let (r, q) ← fictionet_core.queue.Queue.push s.user ev
      match r with
      | core.result.Result.Ok _ =>
        let i ← s.user_octets + octets
        if parks
        then
          let i1 ← s.parked + 1#usize
          ok { s with user := q, user_octets := i, parked := i1 }
        else ok { s with user := q, user_octets := i }
      | core.result.Result.Err _ => ok { s with user := q, overrun := true }) := by
  unfold rules.Http1.emit emitOctets emitParks
  cases ev <;> (congr 1; funext octets; simp only [bind_ok]; congr 1)

/-- Two-way effect lemma for `rules.Http1.emit`. -/
theorem emit_iff (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) (ev : Event B) :
    rules.Http1.emit aR aM cB hH kK cC s ev = ok s' ↔ EmitRun aR s s' ev := by
  rw [emit_unfold_eq]
  constructor
  · intro h
    ok_simp h
    obtain ⟨octets, hoct, h⟩ := h
    obtain ⟨r, h⟩ := h
    obtain ⟨q, hpush, h⟩ := h
    cases r with
    | Ok u =>
      cases u
      ok_simp h
      obtain ⟨i, hi, h⟩ := h
      split at h
      · rename_i hp
        ok_simp h
        obtain ⟨i1, hi1, hs'⟩ := h
        exact .parked octets hoct q hpush i hi hp i1 hi1 hs'.symm
      · rename_i hp
        exact .unparked octets hoct q hpush i hi (by simpa using hp) (ok_eq_ok.mp h).symm
    | Err ev' =>
      exact .overrun octets hoct ev' q hpush (ok_eq_ok.mp h).symm
  · intro h
    cases h with
    | parked octets hoct q hpush i hi hparks i1 hi1 hs' =>
      rw [hoct]; simp only [bind_ok]; rw [hpush]; simp only [bind_ok]
      rw [hi]; simp only [bind_ok, hparks, ↓reduceIte]; rw [hi1]; simp [hs']
    | unparked octets hoct q hpush i hi hparks hs' =>
      rw [hoct]; simp only [bind_ok]; rw [hpush]; simp only [bind_ok]
      rw [hi]; simp [hparks, hs']
    | overrun octets hoct ev' q hpush hs' =>
      rw [hoct]; simp only [bind_ok]; rw [hpush]; simp [hs']

theorem emit_core (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (ev : Event B) :
    Ok (rules.Http1.emit aR aM cB hH kK cC s ev) fun s' =>
      SameCore s s' ∧
      ((s.user.len.val < USER.val ∧ Pushed s.user s'.user [ev]) ∨
       (USER.val ≤ s.user.len.val ∧ Pushed s.user s'.user [])) := by
  intro s' h
  cases (emit_iff aR aM cB hH kK cC s s' ev).mp h with
  | parked _ _ q hpush _ _ _ _ _ hs' | unparked _ _ q hpush _ _ _ hs' =>
    rcases push_ok s.user ev _ hpush with ⟨-, hr, -⟩ | ⟨hlt, -, hq⟩
    · cases hr
    · subst hs'; exact ⟨SameCore.of_rfl, Or.inl ⟨hlt, hq⟩⟩
  | overrun _ _ _ q hpush hs' =>
    rcases push_ok s.user ev _ hpush with ⟨hge, -, hq⟩ | ⟨-, hr, -⟩
    · subst hs'; simp only at hq; subst hq; exact ⟨SameCore.of_rfl, Or.inr ⟨hge, Pushed.refl _⟩⟩
    · cases hr

/-- `emit` leaves `rules` unchanged. -/
theorem emit_rules (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (ev : Event B) :
    Ok (rules.Http1.emit aR aM cB hH kK cC s ev) fun s' => s'.rules = s.rules := fun s' h =>
  (emit_core aR aM cB hH kK cC s ev s' h).1.rules

end Http1EngineRuns
