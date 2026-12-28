import StackProofs.Effect.SocketViewCalls
import StackProofs.Top.Glue.PollReturnsTcpAdd
import StackProofs.Top.Glue.PollReturnsTcpOpen
import StackProofs.Top.Glue.PollReturnsTcpReads
import StackProofs.Top.Glue.PollReturnsTcpSettings
import StackProofs.Top.Glue.PollPublicNetAcceptCases
import StackProofs.Effect.AddTcp
import StackProofs.Effect.Sockets.SynAcknowledged
import StackProofs.Top.Glue.PollNetTraceStepAddTcp
import StackProofs.Top.Glue.PollNetTraceStepSetTcpOptions
import StackProofs.Top.Glue.PollReturnsTcpTable
import TcpLayer.Top.Calls.NamesLeft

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

/-- From a reached state whose table is kept, `listen_fresh` returns. -/
theorem PublicReached.listenFresh_returns (reached : PublicReached p before m)
    (kept : PublicTcpTableKept p before.sockets.tcp) (endpoint : sockets.ListenEndpoint)
    (options : sockets.tcp.TcpOptions) :
    ∃ (fresh : Option sockets.TcpHandle) (next : p.Sockets),
      sockets.listener.SocketSet.listen_fresh p.tcp p.udp before.sockets endpoint options = ok (fresh, next) := by
  obtain ⟨said, left, -⟩ := TcpTop.names_left_spec p.tcp.fictionet_layer_tcpmemoryMemoryInst before.sockets.tcp.host
  cases said with
  | false => exact ⟨_, _, (ListenFreshRun.noName left).run⟩
  | true =>
  obtain ⟨added, ss1, add⟩ := reached.addTcp_returns kept.ready.entries
  cases added with
  | Err u => cases u; exact ⟨_, _, (ListenFreshRun.full left add).run⟩
  | Ok h =>
    have minted := StackEffect.add_tcp_tagged p.storage.tcpEntries add
    obtain ⟨m1, _, _, reached1⟩ := (PublicCall.addTcp_steps reached add).steps
    obtain ⟨_, ts, set⟩ := reached1.setTcpOptions_returns h minted options
    obtain ⟨m2, _, _, reached2⟩ := (PublicCall.setTcpOptions_steps (minted := minted) reached1 set).steps
    obtain ⟨_, ts1, listen⟩ := reached2.listen_returns h minted endpoint
    exact ⟨_, _, (ListenFreshRun.listening left add (StackEffect.tcp_view_set_options _ ▸ set)
      (StackEffect.tcp_view_listen _ ▸ listen)).run⟩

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
  by_cases port : listener.«local».port = 0#u16
  · exact ⟨_, _, _, .port port⟩
  by_cases hop : listener.options.hop_limit = some 0#u8
  · exact ⟨_, _, _, .hopLimit port hop⟩
  have usable : ListenerUsable listener := ⟨port, hop⟩
  obtain ⟨fresh, ss', run⟩ := reached.listenFresh_returns kept listener.«local» listener.options
  cases row : listener.row with
  | none => exact ⟨_, _, _, .unarmed row (listen_fresh_run run) usable⟩
  | some h =>
    have tagged := minted h row
    obtain ⟨status, statusRun⟩ := reached.tcpStatus_returns h tagged
    cases status with
    | Err u => cases u; exact ⟨_, _, _, .stale row statusRun usable⟩
    | Ok st =>
      obtain ⟨_, named, -⟩ := tcpSockets_status_ok_spec statusRun
      obtain ⟨said, asked⟩ := StackEffect.tcpSockets_syn_acknowledged_returns p.storage.tcpLayer named
      have handover := fun (state : st.state ≠ .Listen ∧ st.state ≠ .SynReceived)
          (closed : st.state = .Closed →
            sockets.listener.SocketSet.nothing_to_hand_over p.tcp p.udp before.sockets h = ok false)
          (acked : st.state ≠ .Closed → said = true) =>
        (⟨_, _, _, .handover row statusRun state closed (fun open_ => acked open_ ▸ asked)
            (listen_fresh_run run) usable⟩ :
          ∃ answer ss' kept, AcceptRun p.tcp p.udp before.sockets listener answer ss' kept)
      cases hs : st.state
      case Listen => exact ⟨_, _, _, .pending row statusRun (.inl hs) usable⟩
      case SynReceived => exact ⟨_, _, _, .pending row statusRun (.inr (.inl hs)) usable⟩
      case Closed =>
        obtain ⟨b, nothing⟩ := reached.nothingToHandOver_returns h tagged
        cases b with
        | false => exact handover (by rw [hs]; exact ⟨nofun, nofun⟩) (fun _ => nothing) fun open_ => (open_ hs).elim
        | true =>
          obtain ⟨listened, ts, listenRun⟩ := reached.listen_returns h tagged listener.«local»
          cases listened with
          | Ok u =>
            cases u; exact ⟨_, _, _, .relisten row statusRun hs nothing
              (StackEffect.tcp_view_listen _ ▸ listenRun) usable⟩
          | Err e =>
            obtain ⟨refusal, mapped⟩ := listen_refusal_returns e
            exact ⟨_, _, _, .relistenRefused row statusRun hs nothing
              (StackEffect.tcp_view_listen _ ▸ listenRun) mapped usable⟩
      all_goals
        cases said with
        | true =>
          exact handover (by rw [hs]; exact ⟨nofun, nofun⟩) (fun closed => by rw [hs] at closed; cases closed)
            fun _ => rfl
        | false => exact ⟨_, _, _, .pending row statusRun (.inr (.inr ⟨by rw [hs]; nofun, asked⟩)) usable⟩

#print axioms PublicReached.listenFresh_returns
#print axioms PublicReached.accept_returns

end StackGlue.Poll
