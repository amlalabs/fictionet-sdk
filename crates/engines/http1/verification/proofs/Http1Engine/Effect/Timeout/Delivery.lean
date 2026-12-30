import Http1Engine.Effect.Timeout.TurnSpace
import Http1Engine.Effect.Timeout.CommandSafe

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineRuns
open Http1EngineLengthBody (Pushed bind_eq_ok)
open fictionet_core (Time)
open Http1Timeout

set_option autoImplicit false

namespace Http1Timeout

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

local notation "Engine" => Http1 B H K C HEAD LINES PENDING USER WIRE
local notation "driver" => native (HEAD := HEAD) (LINES := LINES) (PENDING := PENDING)
  (USER := USER) (WIRE := WIRE) aR aM cB hH kK cC

variable {s next : Http1 B H K C HEAD LINES PENDING USER WIRE}

theorem opening_room {opened cfg server knowledge clock}
    (made : Http1.new HEAD LINES PENDING USER WIRE aR aM cB hH kK cC opened cfg server knowledge clock =
      ok (some s)) : ReadSpace s ∧ 6 ≤ WIRE.val := by
  cases (http1_new_iff aR aM cB hH kK cC _ _ _ _ _ _).mp made with
  | unfit _ eq | noDecoder _ _ eq => cases eq
  | created fits _ _ _ _ _ _ _ _ _ wire _ user _ eq fields =>
    cases Option.some.inj eq
    obtain ⟨_, userNew, userHeld⟩ := QueueProofs.new_spec (Event B) USER
    obtain ⟨_, wireNew, wireHeld⟩ := QueueProofs.new_spec (Wire B) WIRE
    rw [ReadSpace, fields.user_eq, fields.wire_eq,
      Result.ok_injective (user.symm.trans userNew), Result.ok_injective (wire.symm.trans wireNew),
      userHeld.1, wireHeld.1]
    cases (http1_fits_iff aR aM cB hH kK cC _ _ _).mp fits with
    | checked _ _ _ add _ _ _ _ _ =>
      rw [rules.RULE_WRITES, rules.READ_WRITES] at add
      have := Http1EngineLengthBody.uadd_ok add
      simp only [List.length_nil]
      refine ⟨⟨?_, ?_⟩, ?_⟩ <;> scalar_tac
    | _ => contradiction

private theorem above_pull_safe {ev} (safe : Safe s)
    (run : Http1.give_above aR aM cB hH kK cC s = ok (ev,next)) : Safe next := by
  obtain ⟨pop, frame⟩ := drain aR aM cB hH kK cC run
  have user := (pop_cost pop).1
  rw [frame]
  intro live
  have prior := safe live
  simp only [Margin] at prior ⊢
  constructor <;> omega

private theorem below_pull_safe {out} (safe : Safe s)
    (run : Http1.give_below aR aM cB hH kK cC s = ok (out,next)) : Safe next := by
  cases (give_down_iff aR aM cB hH kK cC _ _ _).mp run <;> subst next
  case empty | octetsSplit => exact safe
  all_goals
    rename_i pop _
    have wire := (pop_cost pop).1
    intro live
    have prior := safe live
    simp only [Margin] at prior ⊢
    constructor <;> omega

open Http1EnginePortIntake Http1EnginePorts

theorem public_safe {cfg opened turns} (run : Run driver cfg opened turns s) : Safe s := by
  induction run with
  | start made => exact (opening_room aR aM cB hH kK cC made).1.safe
  | more prior ran ih =>
    rename_i action _
    cases action with
    | above => exact command_safe aR aM cB hH kK cC prior ran
    | below => exact input_safe aR aM cB hH kK cC prior ran ih
    | step =>
      have turn := checked_step aR aM cB hH kK cC prior ran
      exact turn_safe aR aM cB hH kK cC turn ih
    | rest =>
      rw [rest_frame aR aM cB hH kK cC ran]
      split <;> exact ih
    | refusedAbove =>
      rw [(take_above_refused aR aM cB hH kK cC ran).1]
      exact ih
    | refusedBelow =>
      rw [(take_below_refused aR aM cB hH kK cC ran).2]
      exact ih
    | giveAbove => exact above_pull_safe aR aM cB hH kK cC ih ran
    | giveBelow => exact below_pull_safe aR aM cB hH kK cC ih ran

theorem http1_delivery_space : DeliverySpace driver :=
  fun _ _ _ _ run live => (public_safe aR aM cB hH kK cC run live).reserve

end Http1Timeout
