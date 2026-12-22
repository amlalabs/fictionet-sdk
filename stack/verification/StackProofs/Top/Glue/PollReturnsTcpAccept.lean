import StackProofs.Top.Glue.PollReturnsTcpAdd
import StackProofs.Top.Glue.PollReturnsTcpClose
import StackProofs.Top.Glue.PollReturnsTcpOpen
import StackProofs.Top.Glue.PollReturnsTcpReads
import StackProofs.Top.Glue.PollReturnsTcpSettings
import StackProofs.Top.Glue.PollPublicNetAcceptCases
import StackProofs.Top.Glue.PollPublicReachedSettingsHandles
import StackProofs.Top.Glue.PollNetTraceStepAddTcp
import StackProofs.Top.Glue.PollNetTraceStepSetTcpOptions
import StackProofs.Top.Glue.PollNetTraceStepListen
import StackProofs.Top.Glue.PollReturnsTcpTable

/-! # `accept` returns from every reached state

Each call `accept` makes is a public call that returns from a reached state, and the state each
leaves is reached again (`PublicCall.Steps`). The fresh row's handle has a tag other than 0. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {m : PublicModel p}

private theorem listen_refusal_returns (e : sockets.tcp.ListenError) :
    ∃ refusal, sockets.listener.listen_refusal e = ok refusal := by
  cases e <;> exact ⟨_, rfl⟩

private theorem options_refusal_returns (e : sockets.tcp.OptionsError) :
    ∃ refusal, sockets.listener.options_refusal e = ok refusal := by
  cases e <;> exact ⟨_, rfl⟩

/-- From a reached state whose table is kept, `listen_fresh` returns. -/
theorem PublicReached.listenFresh_returns (reached : PublicReached p before m)
    (kept : PublicTcpTableKept p before.sockets.tcp) (endpoint : sockets.ListenEndpoint)
    (options : sockets.tcp.TcpOptions) :
    ∃ (answer : core.result.Result (Option sockets.TcpHandle) sockets.listener.AcceptError) (next : p.Sockets),
      sockets.listener.SocketSet.listen_fresh p.tcp p.udp before.sockets endpoint options = ok (answer, next) := by
  obtain ⟨added, ss1, add⟩ := reached.addTcp_returns kept.ready.entries
  cases added with
  | Err u => cases u; exact ⟨_, _, (ListenFreshRun.full add).run⟩
  | Ok h =>
    have minted := add_tcp_handle_tagged add
    obtain ⟨m1, _, _, reached1⟩ := (PublicCall.addTcp_socket_steps reached add).steps
    obtain ⟨set, ts, setRun⟩ := reached1.setTcpOptions_returns h minted options
    cases set with
    | Ok u =>
      cases u
      obtain ⟨m2, _, _, reached2⟩ := (PublicCall.setTcpOptions_socket_steps (minted := minted) reached1 setRun).steps
      obtain ⟨listened, ts1, listenRun⟩ := reached2.listen_returns h minted endpoint
      cases listened with
      | Ok u => cases u; exact ⟨_, _, (ListenFreshRun.listening add setRun listenRun).run⟩
      | Err e =>
        obtain ⟨_, _, _, reached3⟩ := (PublicCall.listen_socket_steps (minted := minted) reached2 listenRun).steps
        obtain ⟨refusal, mapped⟩ := listen_refusal_returns e
        obtain ⟨removed, ss', removeRun⟩ := reached3.removeTcp_returns h minted
        exact ⟨_, _, (ListenFreshRun.listenRefused add setRun listenRun mapped removeRun).run⟩
    | Err e =>
      obtain ⟨_, _, _, reached2⟩ := (PublicCall.setTcpOptions_socket_steps (minted := minted) reached1 setRun).steps
      obtain ⟨refusal, mapped⟩ := options_refusal_returns e
      obtain ⟨removed, ss', removeRun⟩ := reached2.removeTcp_returns h minted
      exact ⟨_, _, (ListenFreshRun.optionsRefused add setRun mapped removeRun).run⟩

/-- From a reached state, `nothing_to_hand_over` returns. -/
private theorem PublicReached.nothingToHandOver_returns (reached : PublicReached p before m)
    (h : sockets.TcpHandle) (minted : h.tag ≠ 0#u64) :
    ∃ b, sockets.listener.SocketSet.nothing_to_hand_over p.tcp p.udp before.sockets h = ok b := by
  obtain ⟨answer, run⟩ := reached.tcpPeek_returns h minted 1#usize
  unfold sockets.listener.SocketSet.nothing_to_hand_over
  simp only [run, Std.bind_ok]
  rcases answer with _ | e
  · exact ⟨_, rfl⟩
  · cases e <;> exact ⟨_, rfl⟩

/-- From a reached state, `accept` returns for every listener whose row, if any, has a tag other
than 0. -/
theorem PublicReached.accept_returns (reached : PublicReached p before m)
    (kept : PublicTcpTableKept p before.sockets.tcp) (listener : sockets.listener.Listening)
    (minted : ∀ h, listener.row = some h → h.tag ≠ 0#u64) :
    (PublicAsk.accept listener minted : PublicAsk p).Returns before := by
  suffices returns : ∃ answer ss' kept, AcceptRun p.tcp p.udp before.sockets listener answer ss' kept by
    obtain ⟨answer, ss', kept, arm⟩ := returns
    exact ⟨answer, ss', kept, arm.run⟩
  cases row : listener.row with
  | none =>
    obtain ⟨fresh, ss', run⟩ := reached.listenFresh_returns kept listener.«local» listener.options
    cases fresh with
    | Ok _ => exact ⟨_, _, _, .unarmed row (listen_fresh_run run)⟩
    | Err _ => exact ⟨_, _, _, .unarmedRefused row (listen_fresh_run run)⟩
  | some h =>
    have tagged := minted h row
    obtain ⟨status, statusRun⟩ := reached.tcpStatus_returns h tagged
    cases status with
    | Err u => cases u; exact ⟨_, _, _, .stale row statusRun⟩
    | Ok st =>
      obtain ⟨fresh, ss', run⟩ := reached.listenFresh_returns kept listener.«local» listener.options
      have handover := fun (state : st.state ≠ .Listen ∧ st.state ≠ .SynReceived)
          (closed : st.state = .Closed →
            sockets.listener.SocketSet.nothing_to_hand_over p.tcp p.udp before.sockets h = ok false) =>
        (⟨_, _, _, .handover row statusRun state closed (listen_fresh_run run)⟩ :
          ∃ answer ss' kept, AcceptRun p.tcp p.udp before.sockets listener answer ss' kept)
      cases hs : st.state
      case Listen => exact ⟨_, _, _, .pending row statusRun (.inl hs)⟩
      case SynReceived => exact ⟨_, _, _, .pending row statusRun (.inr hs)⟩
      case Closed =>
        obtain ⟨b, nothing⟩ := reached.nothingToHandOver_returns h tagged
        cases b with
        | false => exact handover (by rw [hs]; exact ⟨nofun, nofun⟩) (fun _ => nothing)
        | true =>
          obtain ⟨listened, ts, listenRun⟩ := reached.listen_returns h tagged listener.«local»
          cases listened with
          | Ok u => cases u; exact ⟨_, _, _, .relisten row statusRun hs nothing listenRun⟩
          | Err e =>
            obtain ⟨refusal, mapped⟩ := listen_refusal_returns e
            exact ⟨_, _, _, .relistenRefused row statusRun hs nothing listenRun mapped⟩
      all_goals exact handover (by rw [hs]; exact ⟨nofun, nofun⟩) (fun closed => by rw [hs] at closed; cases closed)

#print axioms PublicReached.listenFresh_returns
#print axioms PublicReached.accept_returns

end StackGlue.Poll
