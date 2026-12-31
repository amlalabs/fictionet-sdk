import StackProofs.Top.Accept.ListenerAlong
import StackProofs.Top.Accept.ListenerLaterRefused
import StackProofs.Top.Glue.PollPublicNetListenerCases
import StackProofs.Top.Glue.PollTcpFreshListens
import StackProofs.Top.Glue.PollTcpStateAtRow

/-! # Which sockets of a listener are asked to listen

They are CLOSED: `accept` asks no other, and `ListenerAlong.fresh_closed`: one just added is, once it has its options.
`ListenerAlong.closed_refused`: where TCP refuses such a one, it is for a reason that lasts.

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {s : Settings} {n : Nat} {i : p.Iface} {a b : p.Sockets} {began g told : Program}
  {r more later : Records} {step part : Step} {h : sockets.TcpHandle}

/-- A socket just added is CLOSED, and the options leave it so. -/
theorem ListenerAlong.fresh_closed (along : ListenerAlong s n i began r step a g more) {buffers : sockets.layout.TcpBuffers}
    {options : sockets.tcp.TcpOptions} {taken : core.result.Result Unit sockets.tcp.OptionsError} {table : p.TcpTable}
    (add : sockets.SocketSet.add_tcp p.tcp p.udp a buffers = ok (.Ok h, b))
    (set : sockets.tcp.TcpSockets.set_options p.tcp b.tcp h options = ok (taken, table)) :
    ∃ slot, StackGlue.Poll.StandsAt p.tcp table h slot .Closed := by
  obtain ⟨_, _, stood⟩ := along.stands
  have stands := stood.with_
  obtain ⟨held, ⟨_, _, _, read⟩, unopened⟩ := stands.reached.tcpLive.fresh_unopened stands.table.toTcpRowsNumbered add
  obtain ⟨-, _, _, left, now⟩ := StackEffect.add_tcp_named p.storage.tcpEntries add
  refine ⟨_, tcpSockets_row_of_of_entriesMetaEq (tcpSockets_set_options_metaEq p.storage.tcpEntries set).2.2
    (tcpSockets_row_of_ok_iff.mpr ⟨_, _, left, rfl, now, rfl⟩), ?_⟩
  rw [tcp_state_at (by rw [tcp_set_options_fresh_host add set]; exact read), unopened.closed]
  rfl

private theorem StandsWith.closed_refused {before next : p.State} {m m' : PublicModel p} {n' : Nat}
    (stands : StandsWith codeOffsets s n before m g r) (after : StandsWith codeOffsets s n' next m' told (r.and later))
    {call : PublicCall p before next} {at_ : sockets.ListenEndpoint} (is : shownBy call = .tcpListen h at_ (.Err .InvalidState))
    (closed : ∃ slot, StackGlue.Poll.StandsAt p.tcp before.sockets.tcp h slot .Closed) : ClosedRefused s (r.and later) g h := by
  obtain ⟨slot, row, state⟩ := closed
  cases call <;> cases is
  case listen _ minted ran =>
    rw [StackEffect.tcp_view_listen] at ran
    obtain ⟨_, named, made⟩ := public_tcp_listen_calls (laws := p.storage.tcpLayer) (opens := fun _ => True)
      p.storage.tcpLayer.rows (fun _ _ => trivial) ran
    refine stands.listen_refused_closed minted ran made named
      (tcpRel_of_reached after.reached after.records after.holds) fun nm row_ has read => ?_
    rw [(stands.program.tcpTable.name_row has).2, ← tcp_row_of_slot row] at read
    have is := Library.ok_inj ((tcp_state_at read).symm.trans state)
    cases at_ : row_.incarnation.state <;> rw [at_] at is <;> cases is

/-- **Why a CLOSED socket can't listen**, on the records after the call. -/
theorem ListenerAlong.closed_refused {D : Type} {driver : device.Device D} {device left : D}
    (along : ListenerAlong s n i began r step a g more)
    (call : PublicCall (p.on driver) ⟨i, device, a⟩ ⟨i, left, b⟩) (shown : StepOf call part)
    (after : ListenerAlong s n i began r step b told (more.and later))
    (closed : ∀ h at_, part.call = .tcpListen h at_ (.Err .InvalidState) →
      ∃ slot, StackGlue.Poll.StandsAt p.tcp a.tcp h slot .Closed) :
    ∀ h at_, part.call = .tcpListen h at_ (.Err .InvalidState) → ClosedRefused s (r.and (more.and later)) g h := by
  intro h at_ is
  obtain ⟨_, _, one⟩ := along.stands
  obtain ⟨_, _, two⟩ := after.stands
  rw [← Records.and_and] at two ⊢
  exact (one.on driver device).with_.closed_refused (two.on driver left).with_ (shown.said ▸ is) (closed h at_ is)

end StackAccept
