import Http1Engine.PublicReturns
import Http1Engine.Effect.Returns.Underway
import Http1Engine.Effect.Returns.DecoderHead
import Http1Engine.Lemmas.Runs.Server.Drive
import Http1Engine.Step.Runs.ClientSteps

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

/-- Either side of a connection carries its existing RFC run invariant.
The choices and event log are witnesses, internal to the proof. -/
inductive RunInv (s : Engine) : Prop where
  | server {ch cfg log} {ctx : ServerCtx ch cfg HEAD LINES} (state : ServerInv ctx s log)
  | client {ch cfg log} {ctx : ClientCtx ch cfg HEAD LINES} (state : ClientInvFull ctx s log)

namespace RunInv

theorem initial {opened cfg server knowledge clock}
    (made : Http1.new HEAD LINES PENDING USER WIRE aR aM cB hH kK cC opened cfg server knowledge clock =
      ok (some s)) : RunInv s := by
  cases server
  · obtain ⟨_, inv⟩ := client_initial aR aM cB hH kK cC clientChoices cfg knowledge clock
      clientChoices_strict rfl rfl s made
    exact .client inv
  · obtain ⟨_, inv⟩ := server_initial aR aM cB hH kK cC (requestChoices cfg.decoder) cfg
      knowledge clock (request_strict cfg.decoder) rfl rfl rfl s made
    exact .server inv

theorem time {now} (state : RunInv s)
    (run : rules.Http1.time aR aM cB hH kK cC s now = ok next) : RunInv next := by
  cases state with
  | server h => exact .server (server_time_step aR aM cB hH kK cC h _ run)
  | client h => exact .client (client_time_step aR aM cB hH kK cC h _ run)

theorem stream {ev} (state : RunInv s)
    (run : rules.Http1.receive_stream aR aM cB hH kK cC s ev = ok next) : RunInv next := by
  cases state with
  | server h => exact .server (server_take_below_step aR aM cB hH kK cC h _ run)
  | client h => exact .client (client_take_below_step aR aM cB hH kK cC h _ run)

theorem advance {more} (state : RunInv s)
    (run : rules.Http1.advance aR aM cB hH kK cC s = ok (more, next)) : RunInv next := by
  cases state with
  | server h =>
    obtain ⟨after⟩ := server_advance_step aR aM cB hH kK cC h _ run
    exact .server after.inv
  | client h =>
    obtain ⟨after⟩ := client_advance_step aR aM cB hH kK cC h _ run
    exact .client after.inv

theorem command {cmd} (state : RunInv s)
    (run : rules.Http1.command aR aM cB hH kK cC s cmd = ok next) : RunInv next := by
  cases state with
  | server h =>
    obtain ⟨_, _, after, _⟩ := server_command_step aR aM cB hH kK cC h _ run
    exact .server after
  | client h =>
    obtain ⟨_, after, _⟩ := client_command_step aR aM cB hH kK cC h _ run
    exact .client after

theorem rest {out} (state : RunInv s) (safe : WriterSafe s)
    (run : Http1.rest aR aM cB hH kK cC s = ok (out, next)) : RunInv next := by
  rw [rest_frame aR aM cB hH kK cC run]
  split
  case isFalse => exact state
  case isTrue handed =>
    have dead : s.connection.live = false := by
      cases live : s.connection.live
      · rfl
      · have early := safe.right.right.right.right live
        exact absurd handed (by simp [early])
    cases state with
    | server h =>
      exact .server (ServerInv.of_dead h.is_server h.cfg h.dec_server h.dec_config h.dec_hb
        h.rules_inv h.trace_ok (by simp) dead (h.closed_log (.inl dead)) h.errors_final)
    | client h =>
      exact .client (client_closed_inv h.is_client h.cfg h.dec_server h.dec_config h.dec_hb
        h.rules_inv h.trace_ok h.exch (by simp) h.meth_len (h.closed_log (.dead dead)) (.inl dead))

end RunInv

end Http1EngineReturns
