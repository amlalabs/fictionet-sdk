module
public import Http1Engine.Effect.Http1.Unpark
@[expose] public section

/-! # Effect lemma for `Http1.SourceUpEvent.next` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (ok_eq_ok)

namespace Http1EngineRuns

set_option autoImplicit false

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-- Whether pulling `ev` from `user` calls `unpark`. -/
def pullUnparks {B : Type} : Event B → Bool
  | .RequestHead _ | .ResponseHead _ _ _ | .Interim _ _ _ => true
  | .EndMessage _ trailers => decide (trailers > 0#usize)
  | _ => false

/-- Exact run relation of `Http1.SourceUpEvent.next`. -/
inductive PullRun (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (out : Option (fictionet_codec.machine.Up (Event B))) : Prop where
  | empty (q : fictionet_core.queue.Queue (Event B) USER)
      (hpop : fictionet_core.queue.Queue.pop s.user = ok (none, q))
      (ho : out = none) (hs' : s' = { s with user := q })
  | unparked (ev : Event B) (q : fictionet_core.queue.Queue (Event B) USER)
      (hpop : fictionet_core.queue.Queue.pop s.user = ok (some ev, q))
      (hup : pullUnparks ev = true)
      (hunp : rules.Http1.unpark aR aM cB hH kK cC { s with user := q } = ok s')
      (ho : out = some ev)
  | content (num : U64) (bytes : fictionet_core.byte_stream.octets.Octets B)
      (q : fictionet_core.queue.Queue (Event B) USER)
      (hpop : fictionet_core.queue.Queue.pop s.user = ok (some (.Content num bytes), q))
      (len : Usize) (hlen : fictionet_core.byte_stream.octets.Octets.len aR bytes = ok len)
      (ho : out = some (.Content num bytes))
      (hs' : s' = { s with user := q, user_octets := core.num.Usize.saturating_sub s.user_octets len })
  | other (ev : Event B) (q : fictionet_core.queue.Queue (Event B) USER)
      (hpop : fictionet_core.queue.Queue.pop s.user = ok (some ev, q))
      (hnup : pullUnparks ev = false)
      (hncont : ∀ n b, ev ≠ .Content n b)
      (ho : out = some ev) (hs' : s' = { s with user := q })

/-- Two-way effect lemma for `Http1.SourceUpEvent.next`. -/
theorem pull_iff (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (out : Option (fictionet_codec.machine.Up (Event B))) :
    Http1.Insts.Fictionet_codecMachineSourceUpEvent.next aR aM cB hH kK cC s = ok (out, s') ↔
      PullRun aR aM cB hH kK cC s s' out := by
  unfold Http1.Insts.Fictionet_codecMachineSourceUpEvent.next
  constructor
  · intro h
    ok_simp h
    obtain ⟨o, h⟩ := h
    obtain ⟨q, hpop, h⟩ := h
    cases o with
    | none =>
      simp only [ok_eq_ok, Prod.mk.injEq] at h
      exact .empty q hpop h.1.symm h.2.symm
    | some ev =>
      cases ev with
      | RequestHead _ | ResponseHead _ _ _ | Interim _ _ _ =>
        ok_simp h
        obtain ⟨s1, hunp, h⟩ := h
        simp only [Prod.mk.injEq] at h
        exact .unparked _ q hpop rfl (h.2 ▸ hunp) h.1.symm
      | Content num bytes =>
        ok_simp h
        obtain ⟨len, hlen, h⟩ := h
        obtain ⟨i, hi, h⟩ := h
        have hi' : i = core.num.Usize.saturating_sub s.user_octets len := (ok_eq_ok.mp hi).symm
        subst hi'
        simp only [Prod.mk.injEq] at h
        exact .content num bytes q hpop len hlen h.1.symm h.2.symm
      | EndMessage num trailers =>
        by_cases hgt : trailers > 0#usize
        · simp only [hgt, ↓reduceIte] at h
          ok_simp h
          obtain ⟨s1, hunp, heq⟩ := h
          simp only [Prod.mk.injEq] at heq
          exact .unparked _ q hpop (by simp [pullUnparks, hgt]) (heq.2 ▸ hunp) heq.1.symm
        · simp only [hgt, ↓reduceIte, ok_eq_ok, Prod.mk.injEq] at h
          exact .other _ q hpop (by simp [pullUnparks, hgt]) (fun _ _ hc => by cases hc) h.1.symm h.2.symm
      | Error _ _ | BodyMayProceed _ | StoppedBody _ | HandedOff _ _
      | Recovery _ _ _ _ _ | RepeatWithoutExpect _ | Closed | Refused _ =>
        simp only [ok_eq_ok, Prod.mk.injEq] at h
        exact .other _ q hpop rfl (fun _ _ hc => by cases hc) h.1.symm h.2.symm
  · intro h
    cases h with
    | empty q hpop ho hs' => simp [hpop, ho, hs']
    | unparked ev q hpop hup hunp ho =>
      cases ev with
      | RequestHead _ | ResponseHead _ _ _ | Interim _ _ _ => simp [hpop, hunp, ho]
      | EndMessage num trailers =>
        have hgt : 0 < trailers.val := by simpa [pullUnparks, gt_iff_lt, UScalar.lt_equiv] using hup
        simp [hpop, hgt, hunp, ho]
      | _ => simp [pullUnparks] at hup
    | content num bytes q hpop len hlen ho hs' => simp [hpop, hlen, lift, ho, hs']
    | other ev q hpop hnup hncont ho hs' =>
      cases ev with
      | RequestHead _ | ResponseHead _ _ _ | Interim _ _ _ => simp [pullUnparks] at hnup
      | Content num bytes => exact absurd rfl (hncont num bytes)
      | EndMessage num trailers =>
        have hle : ¬ 0 < trailers.val := by simpa [pullUnparks, gt_iff_lt, UScalar.lt_equiv] using hnup
        simp [hpop, hle, ho, hs']
      | Error _ _ | BodyMayProceed _ | StoppedBody _ | HandedOff _ _
      | Recovery _ _ _ _ _ | RepeatWithoutExpect _ | Closed | Refused _ =>
        simp [hpop, ho, hs']

theorem http1_pull_core (s : Http1 B H K C HEAD LINES PENDING USER WIRE)
    {r : Option (fictionet_codec.machine.Up (Event B)) ×
      Http1 B H K C HEAD LINES PENDING USER WIRE}
    (h : Http1.Insts.Fictionet_codecMachineSourceUpEvent.next aR aM cB hH kK cC s = ok r) :
    SameCore s r.2 := by
  cases (pull_iff aR aM cB hH kK cC s r.2 r.1).mp h with
  | empty _ _ _ hs' | content _ _ _ _ _ _ _ hs' | other _ _ _ _ _ _ hs' =>
    rw [hs']; exact SameCore.of_rfl
  | unparked _ q _ _ hunp _ =>
    exact (SameCore.of_rfl (s' := { s with user := q })).trans
      (unpark_core aR aM cB hH kK cC { s with user := q } r.2 hunp).1

end Http1EngineRuns
