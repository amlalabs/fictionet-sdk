import StackProofs.Top.Accept.TcpCallsBridge
import StackProofs.Top.Accept.TcpHandleRow
import StackProofs.Top.Glue.PollNetTraceSawOne
import StackProofs.Top.Glue.PollTcpHostRanAnswered
import StackProofs.Top.Glue.PollTcpTableRanAccept
import TcpLayer.Top.Calls.OpenedNames

/-! # The connection of a socket that listens was opened passively

`ListensPassive`: TCP's log has no active OPEN of it. So it is never in SYN-SENT, whose SYN an active OPEN sends
(`TcpTop.TcpRel.openedActively_of_synSent`, RFC 9293 3.10.1).

`ListensPassive.step`: every call keeps it. An OPEN is a name's first event, so what was opened before the call stays as
it was opened, and `listen` and `accept` open the row they listen on with a passive OPEN.

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_streams.tcp (TcpName TcpHostCall)
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer LayerEvSettle)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before after : p.State} {o : Offsets} {s : Settings} {g told : Program} {r more : Records}
  {ran : Step} {h : sockets.TcpHandle} {nm : TcpName}

def ListensPassive (g : Program) (r : Records) : Prop :=
  ∀ h nm, (g.listens h).isSome → g.nm h = some nm → ¬ TcpTop.OpenedActively r.tcpLog nm

/-- The one OPEN of the calls is a passive one, and gave the name. -/
def OpensPassive (calls : List UserCall) (nm : TcpName) : Prop :=
  ∃ old call at_, OpensOnce calls old call nm ∧ ListensAt at_ call

private theorem Relisted.listening {calls : List UserCall} {row : sockets.TcpHandle}
    {listener : sockets.listener.Listening} (relisted : Relisted calls g told r row listener)
    (listens : (told.listens h).isSome) (has : told.nm h = some nm) :
    ((g.listens h).isSome ∧ g.nm h = some nm) ∨ OpensPassive calls nm := by
  obtain ⟨_, _, once, at_, rfl, -⟩ := relisted
  by_cases is : h = row
  · obtain rfl := Option.some.inj ((show some _ = _ by simpa [Program.opened, put, is] using has))
    exact .inr ⟨_, _, _, once, at_⟩
  · exact .inl (by simpa [Program.opened, put, is] using And.intro listens has)

private theorem NextRow.listening {calls : List UserCall} {listener kept : sockets.listener.Listening}
    (next : NextRow calls g told s r listener kept) (listens : (told.listens h).isSome) (has : told.nm h = some nm) :
    ((g.listens h).isSome ∧ g.nm h = some nm) ∨ OpensPassive calls nm := by
  rcases next with ⟨-, -, rfl, -⟩ | ⟨_, -, -, -, relisted⟩
  · exact .inl ⟨listens, has⟩
  · exact relisted.listening listens has

/-- A socket that listens after a call has the connection it had, or `listen` or `accept` opened its connection. -/
private theorem Tells.listening (tells : Tells o s r more g told ran) (listens : (told.listens h).isSome)
    (has : told.nm h = some nm) : ((g.listens h).isSome ∧ g.nm h = some nm) ∨
      ((∃ h at_ answer, ran.call = .tcpListen h at_ answer) ∨ ∃ listener answer kept,
        ran.call = .tcpAccept listener answer kept) ∧ OpensPassive (userCalls more.tcpEvents) nm := by
  obtain ⟨tcp, udp, interface⟩ := tells
  generalize ran.call = call at tcp udp interface ⊢
  cases call <;> (try exact .inl (interface rfl ▸ ⟨listens, has⟩))
  case tcpListen _ _ answer =>
    rcases answer with ⟨⟨⟩⟩ | _
    · obtain ⟨-, _, _, once, at_, rfl, runs⟩ := tcp
      exact (Relisted.listening (listener := ⟨none, _, newTcpOptions⟩) ⟨_, _, once, at_, rfl, runs⟩ listens has).imp_right
        (⟨.inl ⟨_, _, _, rfl⟩, ·⟩)
    · exact .inl (tcp.2.2 ▸ ⟨listens, has⟩)
  case tcpConnect handle _ _ answer =>
    rcases answer with ⟨⟨⟩⟩ | _
    · obtain ⟨-, _, _, _, _, -, -, -, rfl, -⟩ := tcp
      refine .inl ?_
      by_cases is : h = handle <;> simp_all [Program.opened, put]
    · exact .inl (tcp.2.1 ▸ ⟨listens, has⟩)
  case tcpAccept listener answer _ =>
    refine Or.imp_right (⟨.inr ⟨_, _, _, rfl⟩, ·⟩) ?_
    rcases answer with (_ | _) | _
    · obtain ⟨-, -, next⟩ := tcp
      generalize listener.row = held at next
      cases held with
      | none => exact next.listening listens has
      | some _ =>
        rcases next.2 with ⟨-, rfl, -⟩ | relisted
        · exact .inl ⟨listens, has⟩
        · exact relisted.listening listens has
    · exact tcp.2.2.2.1.listening listens has
    · exact .inl (tcp.2.1 ▸ ⟨listens, has⟩)
  all_goals try (rename core.result.Result _ _ => answer; cases answer)
  all_goals try cases ‹Unit›
  all_goals try cases ‹Closing›
  all_goals try cases ‹Bool›
  all_goals
    simp only [TellsTcp, TellsUdp] at tcp udp
    (try casesm* _ ∧ _, _ ∨ _, ∃ _, _) <;> subst_vars <;>
      (try simp only [Program.withoutTcp, Program.withoutUdp, Program.ending, put] at listens has) <;> grind

/-- The answer of an OPEN on record. -/
private theorem named_of_opened {events : List LayerEvSettle} {call : TcpHostCall}
    (opened : .opened call nm ∈ userCalls events) : ∃ out, .up (.answer (.inl (.Named nm, out))) ∈ events := by
  have answered (call data answer out call') (is : userCallOf call data answer out = .opened call' nm) :
      answer = .Named nm := by
    cases call <;> cases answer <;> simp_all [userCallOf]
  fun_induction userCalls events <;> grind

/-- Each host call of `listen` and `accept` has its answer right behind it. -/
private theorem answered_of_listen {m next : PublicModel p} {seen : List (PublicObservation p)} {items : List UdpItem}
    {call : PublicCall p before after} (saw : call.Saw m next seen)
    (which : (∃ h at_ answer, shownBy call = .tcpListen h at_ answer) ∨ ∃ listener answer kept,
      shownBy call = .tcpAccept listener answer kept) : TcpTop.CallsAnswered (recordsSeen seen items).tcpEvents := by
  obtain ⟨calls, has, answered⟩ : ∃ calls, call.TcpCallsOf calls ∧ TcpTop.CallsAnswered (tcpHostEvents calls) := by
    cases call with
    | listen _ _ _ _ _ ran =>
      obtain ⟨calls, has, made⟩ := public_tcp_listen_calls (laws := p.storage.tcpLayer) (mtu := 0#u32)
        (opens := fun _ => True) (timed := true) p.storage.tcpLayer.rows (fun _ _ => trivial) ran
      exact ⟨calls, has, made.1.answered⟩
    | accept _ _ _ _ _ ran =>
      obtain ⟨calls, has, made, -⟩ := public_tcp_accept_calls (laws := p.storage.tcpLayer) (mtu := 0#u32)
        (timed := true) p.storage.tcpLayer.rows ran
      exact ⟨calls, has, made.1.answered⟩
    | _ => rcases which with ⟨_, _, _, is⟩ | ⟨_, _, _, is⟩ <;> cases is
  obtain ⟨steps, -, -, rfl⟩ := saw.of_tcp has
  exact (congrArg Records.tcpEvents (recordsSeen_tcpRanSeen (p := p) steps calls)) ▸ answered

/-- **Every call keeps it.** -/
theorem ListensPassive.step {n : Nat} {m next : PublicModel p} {seen : List (PublicObservation p)}
    {items : List UdpItem} {tcpNow : Nat} {call : PublicCall p before after} (passive : ListensPassive g r)
    (reached : PublicReached p before m) (records : RecordsOf n m r) (program : ProgramOf o s before g r)
    (table : PublicTcpTableKept p before.sockets.tcp) (saw : call.Saw m next seen) (follows : m.Follows seen next)
    (reached' : PublicReached p after next)
    (records' : RecordsOf n next (r.and (recordsSeen seen items))) (shown : StepOf call ran)
    (tells : Tells o s (r.and (recordsSeen seen items)) (recordsSeen seen items) g told ran) :
    ListensPassive (told.after o s ran (r.and (recordsSeen seen items)) (recordsSeen seen items) tcpNow)
      (r.and (recordsSeen seen items)) := by
  intro h nm listens has opened
  have rel := reached.tcp
  have rel' := reached'.tcp
  unfold PublicTcpReached at rel rel'
  rw [← records.tcpLog, ← records.tcpEvents] at rel
  rw [follows.base, ← records'.tcpLog, ← records'.tcpEvents] at rel'
  rcases tells.listening listens has with ⟨listened, had⟩ | ⟨which, _, _, _, once, _, _, _, is, -⟩
  · obtain ⟨numbered, _, read, same, -⟩ := program.row_owns table had
    exact passive h nm listened had (TcpTop.TcpRel.opened_before rel' (TcpTop.row_named rel read same numbered) opened)
  · rw [shown.said] at which
    have member := once
    obtain ⟨_, _, split, -⟩ := member
    obtain ⟨_, named⟩ := named_of_opened (split ▸ List.mem_append_right _ (List.mem_cons_self ..))
    obtain ⟨_, _, _, _, _, _, _, _, _, crossed⟩ :=
      TcpTop.TcpRel.active_open_crossed rel rel' (answered_of_listen saw which) named opened
    have active := (once.eq_of_mem (c₂ := .OpenActive ..) (n₂ := nm) (by
      rw [crossed, userCalls_append (by rintro _ ⟨⟩)]
      exact List.mem_append_right _ (List.mem_cons_self ..))).1
    cases is.symm.trans active

#print axioms ListensPassive.step

end StackAccept
