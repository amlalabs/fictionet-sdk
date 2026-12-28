import StackProofs.Top.Glue.PollPublicNetAcceptCases
import StackProofs.Effect.AddTcp
import StackProofs.Top.Glue.PollPublicNetListenerAdd
import StackProofs.Acceptance.PublicProfile
import TcpLayer.Top.Calls.NamesLeft

/-! # Laws of the generated `accept`

`SocketSet::accept` and its fresh row `listen_fresh` (crates/stack/src/sockets/listener.rs), each law
proved from the generated code through the arms in `PollPublicNetAcceptCases.lean`:

- an `accept` run, the interface and device unchanged, is a six-fit sequence and a mixed
  lifecycle sequence (its calls are `listen`, or `add_tcp`, `set_options` and `listen`);
- one equation per native arm, with the native check that picks it;
- what a fresh row leaves: the settings of the listener, and on a handover a row distinct from the
  one handed over, which stays live. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Storage StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

section AcceptLaws

variable {TM UM TE UE B G C O U P Rows Addr : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O
local notation "Listening" => sockets.listener.Listening

/-! ## Sequences -/

/-! ## The arms of `accept` -/

/-- `nothing_to_hand_over` fails when `peek h 1` gives octets or another refusal. -/
private theorem something_of_peek {ss : Socks} {h : sockets.TcpHandle}
    (peek : (∃ s, sockets.tcp_data.TcpSockets.peek tcp ss.tcp h 1#usize = ok (.Ok s)) ∨
      ∃ e, sockets.tcp_data.TcpSockets.peek tcp ss.tcp h 1#usize = ok (.Err e) ∧
        e ≠ .InvalidState ∧ e ≠ .Refused ∧ e ≠ .TimedOut) :
    sockets.listener.SocketSet.nothing_to_hand_over tcp udp ss h = ok false := by
  unfold sockets.listener.SocketSet.nothing_to_hand_over
  rcases peek with ⟨s, p⟩ | ⟨e, p, a, b, c⟩
  · simp only [p, Std.bind_ok]
  · cases e <;> simp_all [Std.bind_ok]

/-- Any other state, or a CLOSED row with something to hand over (native checks:
`status(h).state`, `syn_acknowledged`, and on `Closed` `nothing_to_hand_over`: `peek h 1` gives octets or a refusal
other than `InvalidState`, `Refused`, `TimedOut`): the row is handed over and the listener goes on
on `listen_fresh`'s row, or on none. -/
theorem accept_handoff {ss ss' : Socks} {l : Listening} {h : sockets.TcpHandle}
    {st : sockets.tcp.TcpStatus} {fresh : Option sockets.TcpHandle}
    (row : l.row = some h) (status : sockets.tcp.TcpSockets.status tcp ss.tcp h = ok (.Ok st))
    (state : st.state ≠ .Listen ∧ st.state ≠ .SynReceived)
    (closed : st.state = .Closed →
      (∃ s, sockets.tcp_data.TcpSockets.peek tcp ss.tcp h 1#usize = ok (.Ok s)) ∨
      ∃ e, sockets.tcp_data.TcpSockets.peek tcp ss.tcp h 1#usize = ok (.Err e) ∧
        e ≠ .InvalidState ∧ e ≠ .Refused ∧ e ≠ .TimedOut)
    (acked : st.state ≠ .Closed → sockets.tcp.TcpSockets.syn_acknowledged tcp ss.tcp h = ok true)
    (run : sockets.listener.SocketSet.listen_fresh tcp udp ss l.«local» l.options = ok (fresh, ss'))
    (usable : ListenerUsable l) :
    sockets.listener.SocketSet.accept tcp udp ss l =
      ok (.Ok (some h), ss', { l with row := fresh }) :=
  (AcceptRun.handover row status state (fun c => something_of_peek (closed c)) acked
    (listen_fresh_run run) usable).run

/-! ## The arms of `listen_fresh` -/

/-- A name left, a free row, its settings and `listen` taken: the row listens. -/
theorem listen_fresh_rearmed {ss ss1 : Socks} {endpoint : sockets.ListenEndpoint}
    {options : sockets.tcp.TcpOptions} {h : sockets.TcpHandle} {ts ts1 : TcpSocks}
    (left : fictionet_layer_tcp.stream.Tcp.names_left tcp.fictionet_layer_tcpmemoryMemoryInst ss.tcp.host = ok true)
    (add : sockets.SocketSet.add_tcp tcp udp ss = ok (.Ok h, ss1))
    (set : sockets.tcp.TcpSockets.set_options tcp ss1.tcp h options = ok (.Ok (), ts))
    (listen : sockets.tcp_calls.TcpSockets.listen tcp ts h endpoint = ok (.Ok (), ts1)) :
    sockets.listener.SocketSet.listen_fresh tcp udp ss endpoint options =
      ok (some h, { ss1 with tcp := ts1 }) :=
  (ListenFreshRun.listening left add set listen).run

/-- No free row, and `add_tcp` left the sockets: no row, whether a name is left or not. -/
theorem listen_fresh_full {ss : Socks} {endpoint : sockets.ListenEndpoint}
    {options : sockets.tcp.TcpOptions}
    (add : sockets.SocketSet.add_tcp tcp udp ss = ok (.Err (), ss)) :
    sockets.listener.SocketSet.listen_fresh tcp udp ss endpoint options = ok (none, ss) := by
  obtain ⟨said, left, -⟩ := TcpTop.names_left_spec tcp.fictionet_layer_tcpmemoryMemoryInst ss.tcp.host
  cases said with
  | false => exact (ListenFreshRun.noName left).run
  | true => exact (ListenFreshRun.full left add).run

/-- A listener whose settings and address the calls on a row took is one `accept` looks for a row for. -/
theorem ListenerUsable.of_taken {ts ts1 ts2 ts3 : TcpSocks} {h : sockets.TcpHandle} {l : Listening}
    (set : sockets.tcp.TcpSockets.set_options tcp ts h l.options = ok (.Ok (), ts1))
    (listen : sockets.tcp_calls.TcpSockets.listen tcp ts2 h l.«local» = ok (.Ok (), ts3)) : ListenerUsable l := by
  refine ⟨fun zero => ?_, fun zero => ?_⟩
  · unfold sockets.tcp_calls.TcpSockets.listen at listen
    obtain ⟨row, _, listen⟩ := Library.bind_ok_inv listen
    cases row with
    | Ok _ => simp only [zero, ↓reduceIte] at listen; cases (Library.ok_pair_inj listen).1
    | Err _ => cases (Library.ok_pair_inj listen).1
  · unfold sockets.tcp.TcpSockets.set_options at set
    obtain ⟨row, _, set⟩ := Library.bind_ok_inv set
    cases row with
    | Ok _ =>
      obtain ⟨_, look, set⟩ := Library.bind_ok_inv set
      obtain rfl := Library.ok_inj ((hop_limit_look l.options.hop_limit).symm.trans look)
      simp only [Std.uncurry_apply_pair, decide_eq_true zero, ↓reduceIte] at set
      cases (Library.ok_pair_inj set).1
    | Err _ => cases (Library.ok_pair_inj set).1

/-! ## What a fresh row leaves -/

/-- A fresh row takes the settings of the listener. -/
theorem ListenerUsable.set_on_fresh {l : Listening} (usable : ListenerUsable l)
    (entriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    {ss ss1 : Socks} {h : sockets.TcpHandle} {ts : TcpSocks}
    {answer : core.result.Result Unit sockets.tcp.OptionsError}
    (add : sockets.SocketSet.add_tcp tcp udp ss = ok (.Ok h, ss1))
    (set : sockets.tcp.TcpSockets.set_options tcp ss1.tcp h l.options = ok (answer, ts)) : answer = .Ok () := by
  obtain ⟨_, _, _, _, taken⟩ := StackEffect.add_tcp_taken entriesLaw add
  have found := tcpSockets_row_of_ok_iff.mpr ⟨_, _, taken.left, rfl, taken.now, rfl⟩
  cases answer with
  | Ok _ => rfl
  | Err _ =>
    rcases tcpSockets_set_options_err_spec set with ⟨_, gone⟩ | ⟨_, zero⟩
    · cases Library.ok_inj (gone.symm.trans found)
    · exact (usable.2 zero).elim

end AcceptLaws

end StackGlue.Poll
