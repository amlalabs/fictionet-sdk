import Http1Engine.PublicReturns
import Http1Engine.Effect.Returns.RunInv

open Aeneas Aeneas.Std Result fictionet_engine_http1

set_option autoImplicit false

namespace Http1EngineReturns

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

variable (s : Http1 B H K C HEAD LINES PENDING USER WIRE)

open Http1EngineRuns
open Http1EngineLengthBody (ok_eq_ok bind_eq_ok uadd_ok usub_ok usize_saturating_sub_val)
local notation "Engine" => Http1 B H K C HEAD LINES PENDING USER WIRE

variable {s} {next : Http1 B H K C HEAD LINES PENDING USER WIRE}

open Http1Spec Http1Spec.Ref Http1EnginePorts

local notation "driver" => Http1Timeout.native (HEAD := HEAD) (LINES := LINES) (PENDING := PENDING)
  (USER := USER) (WIRE := WIRE) aR aM cB hH kK cC

theorem RunInv.input (state : RunInv s)
    (call : RetryQueueInput aR aM cB hH kK cC s next) : RunInv next :=
  input_preserves aR aM cB hH kK cC RunInv
    (fun ran h => h.time aR aM cB hH kK cC ran)
    (fun ran h => h.stream aR aM cB hH kK cC ran)
    (fun ran => settle_preserves aR aM cB hH kK cC RunInv
      (fun step h => h.advance aR aM cB hH kK cC step) ran)
    (fun ran h => h.command aR aM cB hH kK cC ran) call state

theorem public_invariant {cfg opened turns} (run : Http1Timeout.Run driver cfg opened turns s) :
    RunInv s := by
  induction run with
  | start made => exact RunInv.initial aR aM cB hH kK cC made
  | more prior ran ih =>
    rename_i action _
    cases action with
    | above | refusedAbove => exact ih.input aR aM cB hH kK cC (.above ran)
    | below | refusedBelow => exact ih.input aR aM cB hH kK cC (.below ran)
    | step => exact ih.input aR aM cB hH kK cC (.step ran)
    | rest =>
      exact ih.rest aR aM cB hH kK cC (Http1Timeout.history_of_run aR aM cB hH kK cC prior).safe.2 ran
    | giveAbove item =>
      cases ih with
      | server h => exact .server (server_pull_step aR aM cB hH kK cC h (r := (item, _)) ran)
      | client h => exact .client (client_pull_step aR aM cB hH kK cC h (r := (item, _)) ran)
    | giveBelow item =>
      cases ih with
      | server h => exact .server (server_give_down_step aR aM cB hH kK cC h (r := (item, _)) ran)
      | client h => exact .client (client_give_down_step aR aM cB hH kK cC h (r := (item, _)) ran)

theorem Underway.invariant {did} (path : Underway aR aM cB hH kK cC s did) : RunInv s := by
  induction path with
  | step run tick => exact (public_invariant aR aM cB hH kK cC run).time aR aM cB hH kK cC tick
  | take run _ tick input =>
    have state := public_invariant aR aM cB hH kK cC run
    exact (state.time aR aM cB hH kK cC tick).stream aR aM cB hH kK cC input
  | more _ ran ih => exact ih.advance aR aM cB hH kK cC ran

theorem RunInv.exchanges (state : RunInv s) (live : s.connection.live = true) :
    ExchangesOk s.server s.exchanges s.oldest s.rules := by
  cases state with
  | server h => rw [h.is_server]; exact h.exch live
  | client h => rw [h.is_client]; exact h.exch live

end Http1EngineReturns
