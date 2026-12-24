import StackProofs.Top.Accept.Put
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
  {h : sockets.TcpHandle} {nm : TcpName}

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

/-- Where the program stopped listening on one socket, a socket that listens is another one. -/
private theorem listening_of_stopped {row : sockets.TcpHandle} {opened : Option TcpName}
    (listens : (put g.listens row none h).isSome) (has : put g.nm row opened h = some nm) :
    (g.listens h).isSome ∧ g.nm h = some nm := by
  by_cases is : h = row <;> simp_all [put]

/-- A socket that listens after a call has the connection it had, or `listen` or `accept` opened its connection. -/
private theorem Tells.listening {step : Step} (tells : Tells o s r more g told step) (listens : (told.listens h).isSome)
    (has : told.nm h = some nm) : ((g.listens h).isSome ∧ g.nm h = some nm) ∨
      ((∃ h at_ answer, step.call = .tcpListen h at_ answer) ∨ ∃ listener answer kept,
        step.call = .tcpAccept listener answer kept) ∧ OpensPassive (userCalls more.tcpEvents) nm := by
  obtain ⟨tcp, udp, interface⟩ := tells
  generalize step.call = call at tcp udp interface ⊢
  cases call <;> (try exact .inl (interface rfl ▸ ⟨listens, has⟩))
  case tcpListen _ _ answer =>
    rcases answer with ⟨⟨⟩⟩ | _
    · obtain ⟨-, _, _, once, at_, rfl, runs⟩ := tcp
      exact (Relisted.listening (listener := ⟨none, _, newTcpOptions⟩) ⟨_, _, once, at_, rfl, runs⟩ listens has).imp_right
        (⟨.inl ⟨_, _, _, rfl⟩, ·⟩)
    · exact .inl (tcp.2.2 ▸ ⟨listens, has⟩)
  case tcpConnect _ _ _ answer =>
    rcases answer with ⟨⟨⟩⟩ | _
    · obtain ⟨-, _, _, _, _, -, -, -, rfl, -⟩ := tcp
      exact .inl (listening_of_stopped listens has)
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
  all_goals
    refine .inl ?_
    rename_i answer
    have := @read_of_put _ _ g.listens told.listens (x := h)
    have := @read_of_put _ _ g.nm told.nm (x := h)
    cases answer <;> dsimp only [TellsTcp, TellsUdp] at tcp udp <;>
      grind [Program.opened, Program.withoutTcp, Program.ending, Program.withoutUdp]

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

/-- TCP's relation, over the records. -/
private theorem tcpRel_on_record {n : Nat} {m : PublicModel p} (reached : PublicReached p before m)
    (records : RecordsOf n m r) :
    TcpTop.TcpRel p.tcp.fictionet_layer_tcpmemoryMemoryInst p.storage.tcpLayer m.base.tcpCfg m.base.tcpKey
      m.base.cookieKey m.base.mtu (tcpAtMtu before.sockets.tcp.host m.base.mtu) r.tcpLog r.tcpEvents := by
  rw [records.tcpLog, records.tcpEvents]
  exact reached.tcp

/-- **Every call keeps it.** -/
theorem ListensPassive.step {step : Step} {n : Nat} {m next : PublicModel p} {seen : List (PublicObservation p)}
    {items : List UdpItem} {tcpNow : Nat} {call : PublicCall p before after} (passive : ListensPassive g r)
    (reached : PublicReached p before m) (records : RecordsOf n m r) (program : ProgramOf o s before g r)
    (table : PublicTcpTableKept p before.sockets.tcp) (saw : call.Saw m next seen)
    (base : next.base = m.base) (reached' : PublicReached p after next)
    (records' : RecordsOf n next (r.and (recordsSeen seen items))) (shown : StepOf call step)
    (tells : Tells o s (r.and (recordsSeen seen items)) (recordsSeen seen items) g told step) :
    ListensPassive (told.after o s step (r.and (recordsSeen seen items)) (recordsSeen seen items) tcpNow)
      (r.and (recordsSeen seen items)) := by
  intro h nm listens has opened
  have rel := tcpRel_on_record reached records
  have rel' := tcpRel_on_record reached' records'
  rw [base] at rel'
  rcases tells.listening listens has with ⟨listened, had⟩ | ⟨which, _, _, _, once, _, _, _, is, -⟩
  · obtain ⟨numbered, _, read, same, -⟩ := program.row_owns table had
    exact passive h nm listened had (rel'.opened_before (TcpTop.row_named rel read same numbered) opened)
  · rw [shown.said] at which
    have member := once
    obtain ⟨_, _, split, -⟩ := member
    obtain ⟨_, named⟩ := named_of_opened (split ▸ List.mem_append_right _ (List.mem_cons_self ..))
    obtain ⟨_, _, _, _, _, _, _, _, _, crossed⟩ :=
      rel.active_open_crossed rel' (answered_of_listen saw which) named opened
    have active := (once.eq_of_mem (c₂ := .OpenActive ..) (n₂ := nm) (by
      rw [crossed, userCalls_append (by rintro _ ⟨⟩)]
      exact List.mem_append_right _ (List.mem_cons_self ..))).1
    cases is.symm.trans active

#print axioms ListensPassive.step

end StackAccept
