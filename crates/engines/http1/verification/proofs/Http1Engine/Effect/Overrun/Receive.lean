import Http1Engine.Effect.Overrun.Close
import Http1Engine.Effect.Http1.ReceiveEnd

/-! # What reading a body puts out -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineRuns
open Http1EngineLengthBody (Ok bind_eq_ok usub_ok)

set_option autoImplicit false

namespace Http1Timeout

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

local notation "Engine" => Http1 B H K C HEAD LINES PENDING USER WIRE

variable {s next : Http1 B H K C HEAD LINES PENDING USER WIRE}

theorem data_fits {rd b}
    (run : rules.Http1.receive_data aR aM cB hH kK cC s rd = ok (b, next)) : Fits s next 1 0 := by
  cases (receive_data_iff ..).mp run <;> grind only [Fits, active_eq, ok.injEq, → emit_fits]

theorem finish_receive_fits {rd n}
    (run : rules.Http1.finish_receive aR aM cB hH kK cC s rd n = ok next) :
    Fits s next 3 1 ∧ (s.server = true → Fits s next 1 0) := by
  cases (finish_receive_iff ..).mp run <;> grind only [Fits, ok.injEq, → emit_fits, → close_fits]

theorem received_end_fits {rd} (run : rules.Http1.receive_end aR aM cB hH kK cC s rd = ok next) :
    Fits s next 3 1 ∧ (s.server = true → Fits s next 1 0) := by
  obtain ⟨r⟩ := (receive_end_iff ..).mp run
  have post := r.hfr
  rw [← Result.ok_injective ((active_eq ..).symm.trans r.hact)] at post
  have h := finish_receive_fits aR aM cB hH kK cC post
  grind only [Fits]

theorem fail_fits {rd reason status}
    (run : rules.Http1.fail_body aR aM cB hH kK cC s rd reason status = ok next) :
    Fits s next 4 1 ∧ (s.server = true → Fits s next 1 0) := by
  cases (fail_body_iff ..).mp run <;> grind only [Fits, → emit_fits, → close_fits]

theorem broken_fits {rd err}
    (run : rules.Http1.body_failure aR aM cB hH kK cC s rd err = ok next) :
    Fits s next 4 1 ∧ (s.server = true → Fits s next 1 0) := by
  obtain ⟨r⟩ := (body_failure_iff ..).mp run
  exact fail_fits aR aM cB hH kK cC r.fail_body

theorem rejected_fits {framing}
    (run : rules.Http1.client_rejected aR aM cB hH kK cC s framing = ok next) : Fits s next 3 1 := by
  cases (client_rejected_iff ..).mp run <;> grind only [Fits, → emit_fits, → close_fits]

private theorem errors_fit :
    ∀ (s : Engine) (number : U64) (left : Usize),
      Ok (rules.Http1.client_eof_loop aR aM cB hH kK cC s number left)
        (fun next => Fits s next left.val 0) := by
  apply rules.Http1.client_eof_loop.fixpoint_induct aR aM cB hH kK cC
    (motive := fun f => ∀ s number left, Ok (f s number left) (fun next => Fits s next left.val 0))
  · exact Ok.admissible3 (fun (s : Engine) _ (left : Usize) (next : Engine) => Fits s next left.val 0)
  · intro f ih s number left next run
    dsimp only at run
    split at run
    · obtain ⟨mid, told, run⟩ := bind_eq_ok.mp run
      obtain ⟨_, _, run⟩ := bind_eq_ok.mp run
      obtain ⟨rest, one, run⟩ := bind_eq_ok.mp run
      have := usub_ok one
      exact ((emit_fits aR aM cB hH kK cC told).trans (ih _ _ _ _ run)).mono (by simp at *; omega) le_rfl
    · cases Result.ok_injective run; simp [Fits]

theorem client_eof_fits (run : rules.Http1.client_eof aR aM cB hH kK cC s = ok next) :
    Fits s next (s.rules.pending.val + 2) 1 := by
  obtain ⟨r⟩ := (client_eof_iff ..).mp run
  have told := errors_fit aR aM cB hH kK cC _ _ _ _ r.hloop
  rw [← Result.ok_injective r.hleft] at told
  have shut := close_fits aR aM cB hH kK cC r.hcl
  exact (told.trans shut).mono le_rfl (by simp)

end Http1Timeout
