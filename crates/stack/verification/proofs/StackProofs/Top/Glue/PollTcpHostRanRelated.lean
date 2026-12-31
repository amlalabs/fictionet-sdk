import RfcFormTcpUniqOwnExt
import StackProofs.Top.Glue.PollTcpHostRan
import TcpLayer.Top.Calls.DialSyn
import TcpLayer.Top.Calls.OpenActiveRan
import TcpLayer.Top.Calls.LeftEntry
import TcpLayer.Top.Calls.LogSteps
import TcpLayer.Top.Calls.MemoryAsked
import TcpLayer.Top.Calls.OpenedEntry
import TcpLayer.Top.Calls.SentEntry
import TcpLayer.Top.Calls.SetRefused
import TcpLayer.Top.Join.RowsHeldRel
import TcpLayer.Top.Join.ResolutionSettleMeets
import TcpLayer.Top.Join.InPlace.Send
import TcpLayer.Top.Join.InPlace.Receive
import TcpLayer.Top.Wake.TextStood
import StackProofs.Top.Glue.PollTcpRowsAgree
import LayerOnTime

/-! # The TCP relation after the host calls of one call on the table -/

open Aeneas Aeneas.Std Result fictionet_core
open Machines Machines.Calls
open TcpProtoSpec.HostCalls (TcpHostConfig tcpNameId tcpReading toHostLog toHostLog_append)
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer LayerEvSettle tcpHostApiWithSettleOn)

set_option autoImplicit false

namespace StackGlue.Poll

/-- What the entries among the steps, which come after `log`, have to do with the calls. -/
structure CallsOnRecord (log : List TcpLayerTopJoin.TcpSettleEv) (calls : List (TcpSettleCall × TcpSettleAnswer))
    (steps : List TcpLayerTopJoin.TcpSettleEv) : Prop where
  /-- Each name that a host call answered with is on the entry of that very OPEN. -/
  opened : ∀ (call : fictionet_interface_streams.tcp.TcpHostCall × Slice U8)
    (nm : fictionet_interface_streams.tcp.TcpName) (out : List U8), (.inl call, .inl (.Named nm, out)) ∈ calls →
    ∃ pair opens user t, tcpReading.above [] (.call call) = .opens opens user.toAsk ∧
      .conn (tcpNameId nm) ⟨pair, some opens, .entry (.user t user)⟩ ∈ toHostLog (TcpLayerTopJoin.project steps)
  /-- Each CLOSE, RELEASE, ABORT or new R2 on record was asked of that connection by a host call that TCP took. -/
  left : ∀ (nm : Nat) (x : TcpProtoSpec.HostForm.Tagged fictionet_interface_datagrams.IcmpMessage) (t : Nat)
    (user : TcpProtoSpec.UserCall), .conn nm x ∈ toHostLog (TcpLayerTopJoin.project steps) →
    x.ev = .entry (.user t user) → TcpTop.Leaves user.toAsk →
    ∃ n call data out, (.inl (call, data), .inl (.Taken, out)) ∈ calls ∧ tcpNameId n = nm ∧ TcpTop.LeavesCall n call
  /-- The SENDs and time limits on record are those that TCP took, in order. -/
  given : ∀ nm, TcpTop.givenOn (TcpProtoSpec.HostForm.subLog nm (toHostLog (TcpLayerTopJoin.project steps))) =
    calls.flatMap (TcpTop.givenBy nm)
  /-- Right after each active OPEN answered with a name, no SYN between its sockets waits. -/
  quiet : ∀ place la lp ra rp data nm out,
    (.inl (.OpenActive place la lp ra rp, data), .inl (.Named nm, out)) ∈ calls →
    ∃ past later, steps = past ++ later ∧ TcpTop.OpenQuiet (log ++ past) nm (TcpTop.askedPair la ra lp rp)
  /-- A connection that refused a SET, named before the calls or by an OPEN of them, has on record what ended it. -/
  refused : ∀ pre post nm setting data why out,
    calls = pre ++ (.inl (.Set nm setting, data), .inl (.Refused why, out)) :: post →
    (tcpNameId nm ∈ TcpProtoSpec.HostForm.names (toHostLog (TcpLayerTopJoin.project log)) ∨
      ∃ question octets, (question, .inl (.Named nm, octets)) ∈ pre) →
    TcpTop.Stopped (TcpProtoSpec.HostForm.subLog (tcpNameId nm) (toHostLog (TcpLayerTopJoin.project (log ++ steps))))
  /-- The calls send nothing but the reset of an ABORT. -/
  sends : TcpLayerTopRowsInvPlus.OnlyAborts (TcpLayerTopJoin.project steps)
  /-- The memory a place got on record came with a settlement that was done. -/
  fitted : ∀ e ∈ steps, ∀ slot memory, e.fitted slot = some memory →
    ∃ at_ : Usize, at_.val = slot ∧ (.inr (.inl (at_, some memory)), .inr (.inl true)) ∈ calls
  /-- A settlement that was done and came with memory is on record. -/
  fits : ∀ (at_ : Usize) memory, (.inr (.inl (at_, some memory)), .inr (.inl true)) ∈ calls →
    ∃ e ∈ steps, e.fitted at_.val = some memory

theorem CallsOnRecord.nil {log : List TcpLayerTopJoin.TcpSettleEv} : CallsOnRecord log [] [] :=
  ⟨fun _ _ _ here => (List.not_mem_nil here).elim, fun _ _ _ _ entry => (List.not_mem_nil entry).elim, fun _ => rfl,
    fun _ _ _ _ _ _ _ _ here => (List.not_mem_nil here).elim,
    fun pre _ _ _ _ _ _ is => (by cases pre <;> cases is), .nil,
    fun _ here => (List.not_mem_nil here).elim, fun _ _ here => (List.not_mem_nil here).elim⟩

/-- The SENDs on record are those that TCP took, in order. -/
theorem CallsOnRecord.sent {log calls steps} (on : CallsOnRecord log calls steps) (nm : Nat) :
    TcpTop.sendsOf (TcpProtoSpec.HostForm.subLog nm (toHostLog (TcpLayerTopJoin.project steps))) =
      calls.flatMap (TcpTop.sentBy nm) := by
  rw [TcpTop.sendsOf_given, on.given, List.filterMap_flatMap]
  exact List.flatMap_congr fun call _ => (TcpTop.sentBy_given call).symm

/-- The time limits on record are those that TCP took, in order. -/
theorem CallsOnRecord.limits {log calls steps} (on : CallsOnRecord log calls steps) (nm : Nat) :
    TcpTop.limitsOf (TcpProtoSpec.HostForm.subLog nm (toHostLog (TcpLayerTopJoin.project steps))) =
      calls.flatMap (TcpTop.limitsBy nm) := by
  rw [TcpTop.limitsOf, on.given, List.filterMap_flatMap]
  rfl

variable {TM B G C O : Type}

variable {mem : fictionet_layer_tcp.memory.Memory TM B G C O}
  {laws : TcpLayerTopInv.TcpStorageLaws mem} {config : TcpHostConfig}
  {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32} {opens : Usize → Prop}
 {now : U64}
  {host last : fictionet_layer_tcp.Tcp TM B G C O} {calls : List (TcpSettleCall × TcpSettleAnswer)}
  {log : List TcpLayerTopJoin.TcpSettleEv} {events : List LayerEvSettle}

/-- One call more, before the others. -/
theorem CallsOnRecord.cons {next : fictionet_layer_tcp.Tcp TM B G C O} {question : TcpSettleCall}
    {answer : TcpSettleAnswer} {es steps : List TcpLayerTopJoin.TcpSettleEv}
    (live : TcpTop.TcpRel mem laws config key cookieKey deviceMtu host log events)
    (after : TcpTop.TcpRel mem laws config key cookieKey deviceMtu next (log ++ es)
      (events ++ [.above (.call question), .up (.answer answer)]))
    (quiet : ∀ place la lp ra rp data nm out, question = .inl (.OpenActive place la lp ra rp, data) →
      answer = .inl (.Named nm, out) → TcpTop.OpenQuiet (log ++ es) nm (TcpTop.askedPair la ra lp rp))
    (sends : TcpLayerTopRowsInvPlus.OnlyAborts (TcpLayerTopJoin.project es))
    (refused : ∀ nm setting data why out, question = .inl (.Set nm setting, data) → answer = .inl (.Refused why, out) →
      tcpNameId nm ∈ TcpProtoSpec.HostForm.names (toHostLog (TcpLayerTopJoin.project log)) →
      TcpTop.Stopped (TcpProtoSpec.HostForm.subLog (tcpNameId nm) (toHostLog (TcpLayerTopJoin.project log))))
    (rest : CallsOnRecord (log ++ es) calls steps) : CallsOnRecord log ((question, answer) :: calls) (es ++ steps) where
  opened call nm out here := by
    rw [TcpLayerTopJoin.project_append, toHostLog_append]
    rcases List.mem_cons.mp here with is | later
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj is
      obtain ⟨_, pair, opens, user, t, asked, reads, entry⟩ :=
        TcpTop.opened_entry live after (List.mem_singleton_self _)
      obtain rfl : _ = call := by simpa using asked
      exact ⟨pair, opens, user, t, reads, List.mem_append_left _ entry⟩
    · obtain ⟨pair, opens, user, t, reads, entry⟩ := rest.opened call nm out later
      exact ⟨pair, opens, user, t, reads, List.mem_append_right _ entry⟩
  left nm x t user entry is leaves := by
    rw [TcpLayerTopJoin.project_append, toHostLog_append] at entry
    rcases List.mem_append.mp entry with one | later
    · obtain ⟨n, call, data, out, asked, taken, named, left⟩ := TcpTop.left_entry live after one is leaves
      exact ⟨n, call, data, out, by simp_all, named, left⟩
    · obtain ⟨n, call, data, out, here, named, left⟩ := rest.left nm x t user later is leaves
      exact ⟨n, call, data, out, List.mem_cons_of_mem _ here, named, left⟩
  given nm := by
    rw [TcpLayerTopJoin.project_append, TcpLayerTopJoin.subLog_hostLog_append, TcpTop.givenOn_append,
      TcpTop.given_entry live after, rest.given, List.flatMap_cons]
  quiet place la lp ra rp data nm out here := by
    rcases List.mem_cons.mp here with is | later
    · obtain ⟨asked, answered⟩ := Prod.mk.inj is
      exact ⟨es, steps, rfl, quiet _ _ _ _ _ _ _ _ asked.symm answered.symm⟩
    · obtain ⟨past, more, rfl, opened⟩ := rest.quiet _ _ _ _ _ _ _ _ later
      exact ⟨es ++ past, more, (List.append_assoc ..).symm, List.append_assoc .. ▸ opened⟩
  refused pre post nm setting data why out is named := by
    cases pre with
    | nil =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.cons.inj is).1
      exact (refused _ _ _ _ _ rfl rfl (named.resolve_right fun ⟨_, _, here⟩ => nomatch here)).append _
    | cons first pre =>
      obtain ⟨rfl, tail⟩ := List.cons.inj is
      rw [← List.append_assoc]
      refine rest.refused pre post nm setting data why out tail ?_
      rw [TcpLayerTopJoin.project_append, toHostLog_append, TcpProtoSpec.HostCalls.Uniq.names_append, List.mem_append]
      rcases named with old | ⟨_, _, here⟩
      · exact .inl (.inl old)
      rcases List.mem_cons.mp here with is | later
      · obtain ⟨-, rfl⟩ := Prod.mk.inj is
        obtain ⟨_, _, _, _, _, _, _, entry⟩ := TcpTop.opened_entry live after (List.mem_singleton_self _)
        exact .inl (.inr (TcpProtoSpec.HostForm.mem_names_of_conn_mem entry))
      · exact .inr ⟨_, _, later⟩
  sends := by rw [TcpLayerTopJoin.project_append]; exact sends.append rest.sends
  fitted e member slot memory gives := by
    rcases List.mem_append.mp member with one | later
    · obtain ⟨at_, is, rfl, rfl⟩ := TcpTop.fitted_entry live after one gives
      exact ⟨at_, is, .head _⟩
    · exact (rest.fitted e later slot memory gives).imp fun _ found => found.imp_right (.tail _)
  fits at_ memory here := by
    rcases List.mem_cons.mp here with is | later
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj is
      exact (TcpTop.entry_fitted live after).imp fun _ found => found.imp_left (List.mem_append_left _)
    · exact (rest.fits at_ memory later).imp fun _ found => found.imp_left (List.mem_append_right _)

/-- The relation after the calls, with the steps they added to TCP's log: none for no call. A log that went
on from `from_` on the clock at `now` still does after them. `CallsOnRecord` says what the calls put on record, and
text that waited through them counts its wait as before. -/
theorem TcpHostRan.stepped (ran : TcpHostRan mem laws deviceMtu opens now host calls last)
    (live : TcpLayerTopJoin.OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu host log events) :
    ∃ steps, TcpLayerTopJoin.OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu last (log ++ steps)
        (events ++ tcpHostEvents calls) ∧ (calls = [] → steps = []) ∧ CallsOnRecord log calls steps ∧
      TcpTop.TextStood mem laws config key cookieKey deviceMtu host log last (log ++ steps) ∧
      (∀ from_,
        Stamped (TcpLayerTopJoin.openResolutionFormWithSettle config deviceMtu key cookieKey) from_ now log →
        Stamped (TcpLayerTopJoin.openResolutionFormWithSettle config deviceMtu key cookieKey) from_ now
          (log ++ steps)) := by
  induction ran generalizing log events with
  | nil host =>
    exact ⟨[], by simpa [tcpHostEvents] using live, fun _ => rfl, .nil, .later .refl [],
      fun _ so_far => by simpa using so_far⟩
  | call admitted _ ran _ ih =>
    obtain ⟨after, at', onTime⟩ := TcpTop.TcpRel.host_steps live admitted ran
    obtain ⟨steps, done, _, onRecord, stood, stamped⟩ := ih after
    exact ⟨_ ++ steps, by simpa [tcpHostEvents, List.append_assoc] using done, nofun,
      .cons live after (fun _ _ _ _ _ _ _ _ asked answered => by
        subst asked answered; exact .of_open live after (TcpTop.open_active_ran ran))
        (TcpTop.hostSteps_onlyAborts _ _) (fun _ _ _ _ _ asked answered named => by
          subst asked answered; exact TcpTop.set_refused live named ran) onRecord,
      by simpa only [List.append_assoc] using ((TcpTop.TextStood.of_call (fun rel' timed => timed.of_host_call live ran rel')
        fun rel' waited from_ => from_.of_host_call live ran rel' waited).later _).trans after stood,
      fun from_ so_far => by
        simpa only [List.append_assoc] using stamped from_ (so_far.grow at' onTime)⟩
  | rows same _ ih =>
    have after := openResolutionRelWithSettle_of_rowsAgree same live
    obtain ⟨steps, done, none_, onRecord, stood, stamped⟩ := ih after
    exact ⟨steps, done, none_, onRecord,
      .trans (.of_call (fun _ timed => timed.of_rows_agree same)
        fun _ _ from_ => from_.of_rows_agree same) after stood, stamped⟩
  | room held _ ih =>
    obtain ⟨steps, done, none_, onRecord, stood, stamped⟩ := ih (live.of_rowsHeld held)
    exact ⟨steps, done, none_, onRecord,
      .trans (.of_call (fun _ timed => timed.of_rows_held held)
        fun _ _ from_ => from_.of_rows_held held) (live.of_rowsHeld held) stood, stamped⟩
  | sent place owned ran written _ ih =>
    obtain ⟨es, after, at', onTime, sends⟩ := TcpLayerTopJoin.send_in_place_open _ _ live place owned ran written
    obtain ⟨steps, done, _, onRecord, stood, stamped⟩ := ih after
    exact ⟨_, by simpa [tcpHostEvents, List.append_assoc] using done, nofun, .cons live after nofun sends nofun onRecord,
      by simpa only [List.append_assoc] using ((TcpTop.TextStood.of_call
        (fun rel' timed => timed.of_send_in_place live place ran rfl
          (fun on => (Bool.or_eq_true ..).mpr (.inl on)) (fun _ _ on => (Bool.or_eq_true ..).mpr (.inr on)) rel') fun rel' waited from_ =>
        from_.of_send_in_place live place ran rfl rel' waited).later es).trans after stood,
      fun from_ so_far => by
        simpa only [List.append_assoc] using stamped from_ (so_far.grow at' onTime)⟩
  | received place owned some_ held consumed _ ih =>
    obtain ⟨es, after, at', onTime, sends⟩ :=
      TcpLayerTopJoin.consume_in_place_open _ live _ place owned some_ held consumed
    obtain ⟨steps, done, _, onRecord, stood, stamped⟩ := ih after
    exact ⟨_, by simpa [tcpHostEvents, List.append_assoc] using done, nofun, .cons live after nofun sends nofun onRecord,
      by simpa only [List.append_assoc] using ((TcpTop.TextStood.of_call
        (fun rel' timed => timed.of_consume_in_place live place consumed rfl (by exact id) rel') fun rel' waited from_ =>
        from_.of_consume_in_place live place consumed rfl rel' waited).later es).trans after stood,
      fun from_ so_far => by
        simpa only [List.append_assoc] using stamped from_ (so_far.grow at' onTime)⟩

theorem TcpHostRan.related (ran : TcpHostRan mem laws deviceMtu opens now host calls last)
    (live : TcpLayerTopJoin.OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu host log events) :
    ∃ steps, TcpLayerTopJoin.OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu last (log ++ steps)
      (events ++ tcpHostEvents calls) :=
  let ⟨steps, after, _⟩ := ran.stepped live
  ⟨steps, after⟩

#print axioms TcpHostRan.stepped

end StackGlue.Poll
