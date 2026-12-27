import NetProofs.Lemmas.Calls.Base
import StackProofs.Effect.AddTcp
import StackProofs.Effect.SetTcpOptions
import StackProofs.Effect.SocketSetTcp
import StackProofs.Top.Glue.PollPublicSocketObservationsTcpOptions
import StackProofs.Top.Glue.PollPublicNetListenerHandlesCore

/-! # A new TCP row

`Net::listen` and `Net::connect` both start with `new_tcp`: it adds a row and
reads the options the row starts with. A new row's options are always read, and
the row takes them back, so neither call is ever refused for them. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackEffect StackGlue.Poll

set_option autoImplicit false

namespace NetCalls

/-- The handle of a row just taken finds that row. -/
theorem tcp_row_found {p : PublicProfile} {before after : p.TcpTable} {h : sockets.TcpHandle}
    {entries final old generation} (taken : TcpRowTaken p.tcp before after h entries final old generation) :
    sockets.tcp.TcpSockets.row_of p.tcp after h = ok (.Ok (UScalar.cast .Usize h.row)) :=
  tcpSockets_row_of_ok_iff.mpr ⟨final, _, taken.left, rfl, taken.now, rfl⟩

/-- A new row's options are always read, and set no hop limit. -/
theorem new_tcp_options_read {p : PublicProfile} {ss next : p.Sockets} {h : sockets.TcpHandle} {answer}
    (added : sockets.SocketSet.add_tcp p.tcp p.udp ss = ok (.Ok h, next))
    (read : sockets.tcp.TcpSockets.options p.tcp next.tcp h = ok answer) :
    ∃ options, answer = .Ok options ∧ options.hop_limit = none := by
  obtain ⟨entries, final, old, generation, taken⟩ := add_tcp_taken p.storage.tcpEntries added
  have settings : ∀ slot entry, TcpSocketAt p.tcp next.tcp h slot entry → entry.settings = sockets.tcp.Settings.NEW := by
    intro slot entry at_
    cases Library.ok_inj (at_.selected.symm.trans (tcp_row_found taken))
    obtain ⟨es, esRead, here⟩ := at_.entryAt
    cases Library.ok_inj (esRead.symm.trans taken.left)
    cases ((slice_getElem?_eq_val _ _).trans here).symm.trans taken.now
    exact newTcpEntry_settings _ _
  cases TcpOptionsObserved.of_run p.storage.tcpEntries
      (fun slot entry at_ => by rw [settings slot entry at_]; exact tcpSettingsFit_new) read with
  | stale refused => cases Library.ok_inj (refused.symm.trans (tcp_row_found taken))
  | settings slot entry options at_ given =>
    refine ⟨options, rfl, ?_⟩
    rw [given.hop_limit, settings slot entry at_]
    simp [sockets.tcp.Settings.NEW, sockets.tcp.Settings.OPENED]

/-- `new_tcp` is these calls of the stack, whether or not they return. -/
theorem new_tcp_eq {p : PublicProfile} (n : NetOf p) :
    fictionet_net.net.Net.new_tcp p.tcp p.udp n = (do
      let r ← sockets.SocketSet.add_tcp p.tcp p.udp n.sockets
      match r.1 with
      | .Err _ => ok (.Err .Full, { n with sockets := r.2 })
      | .Ok h => do
        let read ← sockets.tcp.TcpSockets.options p.tcp r.2.tcp h
        match read with
        | .Ok options => ok (.Ok (h, options), { n with sockets := r.2 })
        | .Err _ => do
          let left ← sockets.SocketSet.remove_tcp p.tcp p.udp r.2 h
          ok (.Err .InvalidHandle, { n with sockets := left.2 })) := by
  unfold fictionet_net.net.Net.new_tcp
  simp only [socket_set_tcp_eq, Std.bind_ok]
  congr 1
  funext ⟨r, next⟩
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      fictionet_net.net.error.Error.Insts.CoreConvertFromFull.from]
  | Ok h =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.uncurry_apply_pair, Std.bind_ok]
    congr 1
    funext read
    cases read with
    | Ok options => rfl
    | Err e =>
      dsimp only
      congr 1
      funext ⟨_, _⟩
      simp [core.convert.IntoFrom.into, fictionet_net.net.error.Error.Insts.CoreConvertFromInvalidHandle.from]

/-- The stack calls of `new_tcp`, what it answered and the network it left. -/
inductive NewTcp {p : PublicProfile} (n : NetOf p) :
    core.result.Result (sockets.TcpHandle × sockets.tcp.TcpOptions) fictionet_net.net.error.Error → NetOf p → Prop
  /-- No row is free. -/
  | full (next : p.Sockets)
      (added : sockets.SocketSet.add_tcp p.tcp p.udp n.sockets = ok (.Err (), next)) :
      NewTcp n (.Err .Full) { n with sockets := next }
  /-- The row is added and its options are read. -/
  | added (h : sockets.TcpHandle) (next : p.Sockets) (options : sockets.tcp.TcpOptions)
      (added : sockets.SocketSet.add_tcp p.tcp p.udp n.sockets = ok (.Ok h, next))
      (read : sockets.tcp.TcpSockets.options p.tcp next.tcp h = ok (.Ok options)) :
      NewTcp n (.Ok (h, options)) { n with sockets := next }

/-- Every run of `new_tcp` is one of the two. -/
theorem new_tcp {p : PublicProfile} {n n' : NetOf p} {answer}
    (ran : fictionet_net.net.Net.new_tcp p.tcp p.udp n = ok (answer, n')) : NewTcp n answer n' := by
  unfold fictionet_net.net.Net.new_tcp at ran
  obtain ⟨⟨r, next⟩, added, ran⟩ := Counted.bind_ok_inv ran
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      error_from_full_eq] at ran
    obtain ⟨rfl, rfl⟩ := ran
    exact .full next added
  | Ok h =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, socket_set_tcp_eq, Std.uncurry, Std.bind_ok] at ran
    obtain ⟨r, read, ran⟩ := Counted.bind_ok_inv ran
    obtain ⟨options, rfl, _⟩ := new_tcp_options_read added read
    simp only [ok.injEq, Prod.mk.injEq] at ran
    obtain ⟨rfl, rfl⟩ := ran
    exact .added h next options added read

/-- The new row takes back the options read from it. -/
theorem new_tcp_options_taken {p : PublicProfile} {ss next : p.Sockets} {h : sockets.TcpHandle}
    {options : sockets.tcp.TcpOptions} {answer : core.result.Result Unit sockets.tcp.OptionsError} {kept : p.TcpTable}
    (added : sockets.SocketSet.add_tcp p.tcp p.udp ss = ok (.Ok h, next))
    (read : sockets.tcp.TcpSockets.options p.tcp next.tcp h = ok (.Ok options))
    (changed : sockets.tcp.TcpSockets.set_options p.tcp next.tcp h options = ok (answer, kept)) :
    answer = .Ok () := by
  obtain ⟨_, _, _, _, taken⟩ := add_tcp_taken p.storage.tcpEntries added
  obtain ⟨_, same, hop⟩ := new_tcp_options_read added read
  cases same
  exact tcp_set_options_taken (tcp_row_found taken) hop changed

end NetCalls
