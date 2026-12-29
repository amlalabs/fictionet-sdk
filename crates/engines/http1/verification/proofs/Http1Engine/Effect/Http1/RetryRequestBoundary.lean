import Http1Engine.Effect.Http1.RetryMemberBoundary

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineRuns Http1EnginePorts
open Http1EngineLengthBody (bind_eq_ok)

set_option autoImplicit false

namespace Http1RetryBoundary

variable {B K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)
  {s : Http1 B Field K C HEAD LINES PENDING USER WIRE}

/-- No earlier turn is needed to reach the field scan on a client. -/
theorem request_ne {opened config knowledge clock}
    (made : Http1.new HEAD LINES PENDING USER WIRE aR aM cB head kK cC opened config false knowledge clock =
      ok (some s)) (f line room wait ctx result) :
    rules.Http1.client_request aR aM cB head kK cC s f line room .None wait ctx ≠ ok result := by
  intro run
  cases (http1_new_iff aR aM cB head kK cC opened _ _ _ _ _).mp made with
  | unfit _ eq | noDecoder _ _ eq => cases eq
  | created fits _ _ _ _ _ created _ _ _ _ _ _ initial eq fields =>
    have same := Option.some.inj eq
    subst initial
    have space := http1_fits_pending_pos aR aM cB head kK cC fits
    have fresh := Http1EngineRules.rules_new_post created
    have allowed : connection.Rules.request_allowed s.rules = ok true := by
      simp [fields.rules_eq, connection.Rules.request_allowed, fresh.stop_requests,
        fresh.pending, fresh.last, UScalar.lt_equiv, space]
    cases (client_request_iff aR aM cB head kK cC _ _ _ _ _ _ _ _).mp run with
    | notReady bad _ => simp [fields.server_eq, fields.write_eq] at bad
    | badRead _ _ bad _ => simp [fields.read_eq, clientRequestReadOk] at bad
    | notAllowed _ _ _ bad _ => rw [allowed] at bad; cases Result.ok_injective bad
    | badKind _ _ _ _ bad _ => cases bad
    | _ => exact facts_ne f _ (by assumption)

end Http1RetryBoundary

namespace Http1EnginePorts

/-- A counted field value leaves space for the increment past its end.
The bound concerns each view, even if the backing slice is larger. -/
theorem FieldSectionBytes.value_lt {H : Type} {api : fields.Head H} {h : H} {n : Nat}
    (counted : FieldSectionBytes api h n) {octets count i field value}
    (bytes : api.octets h = ok octets) (fieldsRead : api.fields h = ok count)
    (inside : i.val < count.val) (entry : api.field h i = ok (some field))
    (part : fields.part octets field.value.start field.value.end = ok value) :
    value.length < n := by
  refine counted.elim fun b more => more.elim fun c rest => rest.elim fun lengths spec => ?_
  obtain ⟨bRead, cRead, _, spec⟩ := spec
  cases Result.ok_injective (bytes.symm.trans bRead)
  cases Result.ok_injective (fieldsRead.symm.trans cRead)
  refine (spec.1 i inside).elim fun other more => more.elim fun m rest => rest.elim fun k line => ?_
  obtain ⟨got, _, valueView, row⟩ := line
  cases Option.some.inj (Result.ok_injective (entry.symm.trans got))
  obtain ⟨v, sliced, width⟩ := valueView
  cases Result.ok_injective (part.symm.trans sliced)
  have := List.le_sum_of_mem (List.mem_of_getElem? row)
  rw [spec.2]
  omega

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

variable {s : Http1 B H K C HEAD LINES PENDING USER WIRE}

theorem request_section_of_room {now f ctx method target version room kind wait returned needed next}
    (refused : Http1.take_above aR aM cB hH kK cC s now
      (.Request f ctx method target version room kind wait) = ok (.Err (.Room returned needed), next)) :
    ∃ n, FieldSectionBytes hH f n ∧ n ≤ Usize.max := by
  have counted := (intake_room aR aM cB hH kK cC refused).2.2.1
  refine counted.elim fun _ rest => rest.elim fun m more => more.elim fun t spec => ?_
  refine spec.elim fun n widths => ?_
  have bounds := And.right (And.right (And.right widths))
  exact ⟨n, bounds.1, by have := bounds.2; scalar_tac⟩

end Http1EnginePorts

namespace Http1RetryBoundary

variable {B K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)
  {s : Http1 B Field K C HEAD LINES PENDING USER WIRE}

private theorem excessive (f : Field) {n : Nat} (counted : FieldSectionBytes head f n) :
    Usize.max < n := by
  have large := counted.value_lt (octets := octets) (count := 1#usize)
    (value := octets) (i := 0#usize) rfl rfl (by decide) (by exact rfl) (by
      simp only [fictionet_codec.parse.Span.EMPTY]; exact whole)
  simpa only [Slice.length, size] using large

theorem request_room_ne {now f ctx method target version room kind wait returned needed next} :
    Http1.take_above aR aM cB head kK cC s now
      (.Request f ctx method target version room kind wait) ≠ ok (.Err (.Room returned needed), next) := by
  intro refused
  obtain ⟨_, counted, bound⟩ := request_section_of_room aR aM cB head kK cC refused
  exact Nat.not_lt_of_ge bound (excessive f counted)

/-- With an available command slot, even the public request fails to
return. The count cannot fit and dispatch reaches the field scan. -/
theorem take_request_ne {opened config knowledge clock}
    (made : Http1.new HEAD LINES PENDING USER WIRE aR aM cB head kK cC opened config false knowledge clock =
      ok (some s))
    (available : rules.Http1.takes_command aR aM cB head kK cC s = ok true)
    (f ctx method target version room wait result) :
    Http1.take_above aR aM cB head kK cC s s.now
      (.Request f ctx method target version room .None wait) ≠ ok result := by
  have live : s.connection.live = true := by
    cases (http1_new_iff aR aM cB head kK cC opened _ _ _ _ _).mp made with
    | unfit _ eq | noDecoder _ _ eq => cases eq
    | created _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq fields =>
      cases Option.some.inj eq
      exact fields.live_eq
  intro run
  simp only [Http1.take_above, rules.Http1.room_above, available, bind_ok, ↓reduceIte] at run
  obtain ⟨count, short, run⟩ := bind_eq_ok.mp run
  cases count with
  | some needed =>
    apply request_room_ne aR aM cB kK cC (s := s) (now := s.now) (f := f) (ctx := ctx)
      (method := method) (target := target) (version := version) (room := room)
      (kind := .None) (wait := wait) (needed := needed) (next := s)
      (returned := .Request f ctx method target version room .None wait)
    simp only [Http1.take_above, rules.Http1.room_above, available, bind_ok, ↓reduceIte, short]
  | none =>
    simp only [http1_time_eq, gt_iff_lt, lt_self_iff_false, ↓reduceIte, bind_ok] at run
    obtain ⟨_, command, _⟩ := bind_eq_ok.mp run
    simp only [rules.Http1.command, live, ↓reduceIte] at command
    obtain ⟨_, step, _⟩ := bind_eq_ok.mp command
    obtain ⟨_, request, _⟩ := bind_eq_ok.mp step
    exact request_ne aR aM cB kK cC made _ _ _ _ _ _ request

end Http1RetryBoundary
