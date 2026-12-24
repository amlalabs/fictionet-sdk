import TcpLayer.Effect.Tcp.HostAbort
import TcpLayer.Effect.Tcp.HostCall
import TcpLayer.Effect.Tcp.HostClose
import TcpLayer.Effect.Tcp.HostOpenActive
import TcpLayer.Effect.Tcp.HostOpenPassive
import TcpLayer.Effect.Tcp.HostReceive
import TcpLayer.Effect.Tcp.HostSend
import TcpLayer.Effect.Tcp.HostSet
import TcpLayer.Effect.Tcp.HostStatus
import TcpLayer.Lemmas.Walk
import TcpLayer.Top.Join.ResolutionHost.CallRows

/-! # Which answers a call of the host may have

An OPEN is answered with a name of the row asked for or refused, and no other call with a name; a `Set`, an ABORT and a
RELEASE are taken or refused. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

/-- A passive OPEN is answered with a name of the row asked for, or refused. -/
theorem host_open_passive_answer {s s' : Tcp M Bf Rn Rw Ow} {row : Usize} {port : U16}
    {bound : fictionet_interface_streams.tcp.TcpBound} {ans : fictionet_interface_streams.tcp.TcpHostAnswer}
    (run : Tcp.host_open_passive mem s row port bound = ok (ans, s')) :
    (∃ g, ans = .Named { row, generation := g }) ∨ ∃ e, ans = .Refused e := by
  cases (TcpLayerHostOpenPassive.host_open_passive_effect mem s row port bound ans s').mp run with
  | opened => exact .inl ⟨_, rfl⟩
  | _ => exact .inr ⟨_, rfl⟩

theorem host_call_open_passive_answer {s s' : Tcp M Bf Rn Rw Ow}
    {now : U64} {row : Usize} {port : U16} {bound : fictionet_interface_streams.tcp.TcpBound}
    {ans : fictionet_interface_streams.tcp.TcpHostAnswer}
    (run : Tcp.host_call mem s now (.OpenPassive row port bound) = ok (ans, s')) :
    (∃ g, ans = .Named { row, generation := g }) ∨ ∃ e, ans = .Refused e := by
  rw [TcpEffect.Tcp.host_call_eq] at run
  obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  exact host_open_passive_answer run

/-- An active OPEN is answered with a name of the row asked for, or refused. -/
theorem host_open_active_answer {s s' : Tcp M Bf Rn Rw Ow}
    {now : U64} {row : Usize} {here there : fictionet_core.addresses.Address × U16} {mtu : U32}
    {ans : fictionet_interface_streams.tcp.TcpHostAnswer}
    (run : Tcp.host_open_active mem s now row here there mtu = ok (ans, s')) :
    (∃ g, ans = .Named { row, generation := g }) ∨ ∃ e, ans = .Refused e := by
  obtain ⟨la, lp⟩ := here
  obtain ⟨ra, rp⟩ := there
  rw [TcpEffect.Tcp.host_open_active_eq] at run
  simp only [TcpEffect.open_active_on_device_eq] at run
  repeat' (first
    | (obtain ⟨rfl, _⟩ := Library.ok_pair_inj run; exact .inl ⟨_, rfl⟩)
    | (obtain ⟨rfl, _⟩ := Library.ok_pair_inj run; exact .inr ⟨_, rfl⟩)
    | (have hb := Library.bind_ok_inv run; obtain ⟨_, _, run⟩ := hb); split_pairs
    | (simp only [Aeneas.Std.uncurry_apply_pair] at run)
    | (split at run))

theorem host_call_open_active_answer {s s' : Tcp M Bf Rn Rw Ow}
    {now : U64} {row : Usize} {la ra : fictionet_core.addresses.Address} {lp rp : U16}
    {ans : fictionet_interface_streams.tcp.TcpHostAnswer}
    (run : Tcp.host_call mem s now (.OpenActive row la lp ra rp) = ok (ans, s')) :
    (∃ g, ans = .Named { row, generation := g }) ∨ ∃ e, ans = .Refused e := by
  rw [TcpEffect.Tcp.host_call_eq] at run
  obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  exact host_open_active_answer run

/-- `host_call (.Set nm setting)` answers either `Taken` or `Refused ConnectionDoesNotExist`. -/
theorem host_call_set_answer {s s' : Tcp M Bf Rn Rw Ow} {now : U64}
    {nm : fictionet_interface_streams.tcp.TcpName} {setting : fictionet_interface_streams.tcp.TcpSetting}
    {ans : fictionet_interface_streams.tcp.TcpHostAnswer}
    (run : Tcp.host_call mem s now (.Set nm setting) = ok (ans, s')) :
    ans = .Taken ∨ ans = .Refused .ConnectionDoesNotExist := by
  rw [TcpEffect.Tcp.host_call_eq] at run
  obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  rw [TcpEffect.Tcp.host_set_eq] at run
  obtain ⟨⟨o, _⟩, _, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  cases o with
  | none =>
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    exact .inr rfl
  | some row =>
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    split at run
    · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
      exact .inr rfl
    · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      split at run
      · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
        exact .inl rfl
      · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
        exact .inl rfl

/-- `host_call (.Abort nm)` answers either `Taken` or `Refused`. -/
theorem host_call_abort_answer {s s' : Tcp M Bf Rn Rw Ow} {now : U64}
    {nm : fictionet_interface_streams.tcp.TcpName}
    {ans : fictionet_interface_streams.tcp.TcpHostAnswer}
    (run : Tcp.host_call mem s now (.Abort nm) = ok (ans, s')) :
    ans = .Taken ∨ ∃ e, ans = .Refused e := by
  rw [TcpEffect.Tcp.host_call_eq] at run
  obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  rw [TcpEffect.Tcp.host_abort_eq] at run
  obtain ⟨⟨o, _⟩, _, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  cases o with
  | none =>
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    exact .inr ⟨_, rfl⟩
  | some row =>
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    split at run
    · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨⟨res, row2⟩, _, run⟩ := Library.bind_ok_inv run
      simp only [Std.uncurry_apply_pair] at run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      cases res with
      | Ok _ =>
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
        exact .inl rfl
      | Err _ =>
        obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
        exact .inr ⟨_, rfl⟩
    · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
      exact .inr ⟨_, rfl⟩

/-- `host_call (.Release nm)` answers either `Taken` or `Refused ConnectionDoesNotExist`. -/
theorem host_call_release_answer {s s' : Tcp M Bf Rn Rw Ow} {now : U64}
    {nm : fictionet_interface_streams.tcp.TcpName}
    {ans : fictionet_interface_streams.tcp.TcpHostAnswer}
    (run : Tcp.host_call mem s now (.Release nm) = ok (ans, s')) :
    ans = .Taken ∨ ans = .Refused .ConnectionDoesNotExist := by
  rw [TcpEffect.Tcp.host_call_eq] at run
  obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  rw [TcpEffect.Tcp.host_release_eq] at run
  obtain ⟨⟨o, _⟩, _, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  cases o with
  | none =>
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    exact .inr rfl
  | some row =>
    obtain ⟨closed, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    exact .inl rfl

/-- Follows every path of `run` to its answer, which is not the one it is said to be. -/
local macro "each_answer" run:ident : tactic => `(tactic|
  (repeat' first
    | (have step := Library.bind_ok_inv $run; clear $run; obtain ⟨_, _, $run⟩ := step); split_pairs
    | simp only [Std.uncurry_apply_pair] at $run:ident
    | split at $run:ident
   all_goals exact absurd $run (by simp)))

/-- Only an OPEN is answered with a name. -/
theorem host_call_named_opens {s s' : Tcp M Bf Rn Rw Ow} {now : U64}
    {call : fictionet_interface_streams.tcp.TcpHostCall} {nm : fictionet_interface_streams.tcp.TcpName}
    (run : Tcp.host_call mem s now call = ok (.Named nm, s')) : TcpLayerTopJoin.opensCall call = true := by
  rw [TcpEffect.Tcp.host_call_eq] at run
  obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
  cases call with
  | OpenActive | OpenPassive => rfl
  | Status =>
    obtain ⟨_, status, run⟩ := Library.bind_ok_inv run
    cases (Library.ok_pair_inj run).1
    rw [TcpEffect.Tcp.host_status_eq] at status
    each_answer status
  | _ =>
    simp only [Std.uncurry_apply_pair, TcpEffect.Tcp.host_send_eq, TcpEffect.Tcp.host_receive_eq,
      TcpEffect.Tcp.host_close_eq, TcpEffect.Tcp.host_release_eq, TcpEffect.Tcp.host_abort_eq,
      TcpEffect.Tcp.host_set_eq] at run
    each_answer run

#print axioms host_call_named_opens
#print axioms host_call_open_passive_answer
#print axioms host_call_open_active_answer
#print axioms host_call_set_answer
#print axioms host_call_abort_answer
#print axioms host_call_release_answer

end TcpTop
