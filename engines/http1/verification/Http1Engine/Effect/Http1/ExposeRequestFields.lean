module
public import Http1Engine.Effect.Http1.Shared
import all FictionetEngineHttp1.Groups.rules_Http1_expose_request_fields_loop
@[expose] public section

/-! # Effect lemma for `rules.Http1.expose_request_fields` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (Ok ok_eq_ok)

namespace Http1EngineRuns

set_option autoImplicit false

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-- Exact run relation of `rules.Http1.expose_request_fields`. -/
inductive ExposeRequestFieldsRun (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (absolute : Bool) : Prop where
  | absolute (habs : absolute = true) (count : Usize)
      (hcnt : fictionet_proto_http1.http1.decoder.Decoder.impl.fields s.decoder = ok count)
      (a : Array Usize LINES) (b : Bool) (visible : Usize)
      (hloop : rules.Http1.expose_request_fields_loop aR aM cB hH kK cC s.config
        s.clock s.server s.decoder s.encoder s.read s.write s.rules s.exchanges s.oldest
        s.handed s.pending_handoff s.now s.last_activity s.wire s.front s.wire_octets
        s.user s.user_octets s.parked s.abandoned s.segment s.carry s.head_at s.field_rows
        s.below s.overrun s.connection s.reading s.history 0#usize 0#usize count = ok (a, b, visible))
      (hs' : s' = { s with field_rows := a, visible_fields := some visible, overrun := b })
  | relative (habs : absolute = false) (hs' : s' = { s with visible_fields := none })

/-- Two-way effect lemma for `rules.Http1.expose_request_fields`. -/
theorem expose_request_fields_iff (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (absolute : Bool) :
    rules.Http1.expose_request_fields aR aM cB hH kK cC s absolute = ok s' ↔
      ExposeRequestFieldsRun aR aM cB hH kK cC s s' absolute := by
  unfold rules.Http1.expose_request_fields
  constructor
  · intro h
    cases habs : absolute with
    | true =>
      rw [habs] at h; simp only [↓reduceIte] at h
      ok_simp h
      obtain ⟨cnt, hcnt, h⟩ := h
      obtain ⟨a, h⟩ := h
      obtain ⟨b, h⟩ := h
      obtain ⟨vis, hloop, hs'⟩ := h
      exact .absolute rfl cnt hcnt a b vis hloop hs'.symm
    | false =>
      rw [habs] at h; simp only [Bool.false_eq_true, ↓reduceIte, ok_eq_ok] at h
      exact .relative rfl h.symm
  · intro h
    cases h with
    | absolute habs cnt hcnt a b vis hloop hs' =>
      simp [habs, hcnt, hloop, hs']
    | relative habs hs' => simp [habs, hs']

/-- `expose_request_fields` keeps all core fields and `user`. -/
theorem expose_request_fields_core (s : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (absolute : Bool) :
    Ok (rules.Http1.expose_request_fields aR aM cB hH kK cC s absolute) fun s' =>
      SameCore s s' ∧ s'.user = s.user := by
  intro s' h
  cases (expose_request_fields_iff aR aM cB hH kK cC s s' absolute).mp h with
  | absolute _ _ _ _ _ _ _ hs' | relative _ hs' =>
    subst hs'; exact ⟨SameCore.of_rfl, rfl⟩

/-- `expose_request_fields` leaves the rule state as it is. -/
theorem expose_rules (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (absolute : Bool) :
    Ok (rules.Http1.expose_request_fields aR aM cB hH kK cC s absolute) fun s' =>
      s'.rules = s.rules := fun s' h =>
  (expose_request_fields_core aR aM cB hH kK cC s absolute s' h).1.rules

end Http1EngineRuns
