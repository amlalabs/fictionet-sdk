import Http1Engine.Effect.Overrun.Receive

/-! # What a response head puts out -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineRuns

set_option autoImplicit false

namespace Http1Timeout

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

local notation "Engine" => Http1 B H K C HEAD LINES PENDING USER WIRE

variable {s mid next : Http1 B H K C HEAD LINES PENDING USER WIRE}

private theorem proceed_fits {status n}
    (run : clientInterimProceed aR aM cB hH kK cC s status n = ok next) : Fits s next 1 0 := by
  unfold clientInterimProceed at run
  split at run
  · cases body : s.write <;> rw [body] at run
    case Body w =>
      dsimp only at run
      split at run <;> grind only [Fits, → emit_fits, ok.injEq]
    all_goals cases Result.ok_injective run; simp [Fits]
  · cases Result.ok_injective run; simp [Fits]

private theorem interim_fits {status modern close faulty after}
    (run : rules.Http1.client_interim aR aM cB hH kK cC s status modern close faulty after =
      ok next) : Fits s next 5 1 := by
  cases (client_interim_iff ..).mp run <;>
    grind only [Fits, → proceed_fits, active_eq, ok.injEq, → emit_fits, → close_fits]

private theorem upgrade_fits (run : rules.Http1.client_upgrade aR aM cB hH kK cC s = ok next) :
    Fits s next 3 0 := by
  cases (client_upgrade_iff ..).mp run <;>
    grind only [Fits, → drop_fits, → emit_fits, → hand_over_fits]

private theorem prefix_fits {exchange status kind modern closes}
    (p : ClientFinalPrefix aR aM cB hH kK cC s mid exchange status kind modern closes) :
    Fits s mid 3 1 := by
  have drop := drop_fits aR aM cB hH kK cC p.hdrop
  have active := p.hact
  have stop := p.hstop
  have told := emit_fits aR aM cB hH kK cC p.he1
  have again := p.he2
  split at stop <;> split at again <;>
    grind only [Fits, active_eq, ok.injEq, → stop_body_fits, → emit_fits]

private theorem final_fits {exchange status kind modern closes explicit}
    (run : rules.Http1.client_final aR aM cB hH kK cC s exchange status kind modern closes explicit =
      ok next) : Fits s next 6 2 := by
  cases (client_final_iff ..).mp run with
  | empty _ p _ _ _ finish =>
    exact (prefix_fits aR aM cB hH kK cC p).trans (finish_receive_fits aR aM cB hH kK cC finish).1
  | body _ p =>
    have := prefix_fits aR aM cB hH kK cC p
    grind only [Fits]

theorem response_fits (run : rules.Http1.response_head aR aM cB hH kK cC s = ok next) :
    Fits s next 6 2 := by
  cases (response_head_iff ..).mp run
  case final call => exact final_fits aR aM cB hH kK cC call
  case interim call => exact (interim_fits aR aM cB hH kK cC call).mono (by simp) (by simp)
  case upgrade call => exact (upgrade_fits aR aM cB hH kK cC call).mono (by simp) (by simp)
  case invalidUpgrade call =>
    obtain ⟨r⟩ := (client_invalid_upgrade_iff ..).mp call
    have := emit_fits aR aM cB hH kK cC r.he1
    have := close_fits aR aM cB hH kK cC r.hcl
    grind only [Fits]
  case tunnel call =>
    obtain ⟨r⟩ := (client_tunnel_iff ..).mp call
    have := drop_fits aR aM cB hH kK cC r.hdrop
    have := emit_fits aR aM cB hH kK cC r.hemit
    have := hand_over_fits aR aM cB hH kK cC r.hho
    grind only [Fits]
  case idle => grind only [Fits]

end Http1Timeout
