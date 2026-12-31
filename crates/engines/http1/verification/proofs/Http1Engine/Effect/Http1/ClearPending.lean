module
public import Http1Engine.Effect.Http1.Shared
import all FictionetEngineHttp1.Groups.rules_Http1_clear_pending_loop
@[expose] public section

/-! # Effect lemma for `rules.Http1.clear_pending` and `clear_pending_loop` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (Ok ok_eq_ok bind_eq_ok)

namespace Http1EngineRuns

set_option autoImplicit false

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-- Exact equation for `rules.Http1.clear_pending`. -/
theorem clear_pending_eq (s : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    rules.Http1.clear_pending aR aM cB hH kK cC s = rules.Http1.clear_pending_loop s 0#usize := rfl

/-- Fields kept by `clear_pending`. -/
structure ClearPendingPost (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) : Prop where
  server : s'.server = s.server
  config : s'.config = s.config
  rules : s'.rules = s.rules
  read : s'.read = s.read
  write : s'.write = s.write
  connection : s'.connection = s.connection
  decoder : s'.decoder = s.decoder
  reading : s'.reading = s.reading
  segment : s'.segment = s.segment
  carry : s'.carry = s.carry
  below : s'.below = s.below
  user : s'.user = s.user
  wire : s'.wire = s.wire
  front : s'.front = s.front
  wire_octets : s'.wire_octets = s.wire_octets

/-- Only the table of exchanges changes. -/
theorem clear_pending_frame (s : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    Ok (rules.Http1.clear_pending aR aM cB hH kK cC s) fun s' =>
      ∃ t, s' = { s with exchanges := t } := by
  have hloop : ∀ (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (row : Usize),
      Ok (rules.Http1.clear_pending_loop s row) fun s' => ∃ t, s' = { s with exchanges := t } := by
    apply rules.Http1.clear_pending_loop.fixpoint_induct
      (motive := fun f => ∀ (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (row : Usize),
        Ok (f s row) fun s' => ∃ t, s' = { s with exchanges := t })
    · exact Ok.admissible2 (fun (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (_ : Usize)
        (s' : Http1 B H K C HEAD LINES PENDING USER WIRE) => ∃ t, s' = { s with exchanges := t })
    · intro f ih s row s' h
      dsimp only at h
      split at h
      · obtain ⟨⟨_, t1⟩, _, h⟩ := bind_eq_ok.mp h
        obtain ⟨row1, _, h⟩ := bind_eq_ok.mp h
        exact ih { s with exchanges := t1 } row1 s' h
      · ok_simp h
        exact ⟨_, h.symm⟩
  rw [clear_pending_eq]
  exact hloop s 0#usize

theorem clear_pending_core (s : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    Ok (rules.Http1.clear_pending aR aM cB hH kK cC s) fun s' => ClearPendingPost s s' := by
  intro s' h
  obtain ⟨_, rfl⟩ := clear_pending_frame aR aM cB hH kK cC s s' h
  constructor <;> rfl

end Http1EngineRuns
