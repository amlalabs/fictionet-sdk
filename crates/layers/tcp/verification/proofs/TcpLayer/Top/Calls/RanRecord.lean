import LayerOnTime
import RfcFormTcpUniqOwnExt
import TcpLayer.Top.Calls.DialSyn
import TcpLayer.Top.Calls.LeftEntry
import TcpLayer.Top.Calls.MemoryAsked
import TcpLayer.Top.Calls.OpenActiveRan
import TcpLayer.Top.Calls.OpenedEntry
import TcpLayer.Top.Calls.SentEntry
import TcpLayer.Top.Calls.SetRefused
import TcpLayer.Top.Ran.Walk

/-! # What a run of calls puts on record

`CallsRan.stepped`: the relation of TCP after the calls, with the entries that they added to its log, and what those have
to do with the calls (`CallsOnRecord`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls
open TcpLayerTopInv TcpLayerTopJoin TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopRowsInvPlus (OnlyAborts)
open TcpRan (RowStep)
open fictionet_interface_datagrams (IcmpMessage)
open fictionet_interface_streams.tcp (TcpName TcpHostCall)

set_option autoImplicit false

namespace TcpTop

local notation "Ran" => List (TcpSettleCall × TcpSettleAnswer)

/-- What the entries among the steps, which come after `log`, have to do with the calls. -/
structure CallsOnRecord (log : List TcpSettleEv) (calls : Ran)
    (steps : List TcpSettleEv) : Prop where
  /-- Each name that a host call answered with is on the entry of that very OPEN. -/
  opened : ∀ (call : TcpHostCall × Slice U8)
    (nm : TcpName) (out : List U8), (.inl call, .inl (.Named nm, out)) ∈ calls →
    ∃ pair opens user t, tcpReading.above [] (.call call) = .opens opens user.toAsk ∧
      .conn (tcpNameId nm) ⟨pair, some opens, .entry (.user t user)⟩ ∈ toHostLog (project steps)
  /-- Each CLOSE, RELEASE, ABORT or new R2 on record was asked of that connection by a host call that TCP took. -/
  left : ∀ (nm : Nat) (x : Tagged IcmpMessage) (t : Nat)
    (user : UserCall), .conn nm x ∈ toHostLog (project steps) →
    x.ev = .entry (.user t user) → Leaves user.toAsk →
    ∃ n call data out, (.inl (call, data), .inl (.Taken, out)) ∈ calls ∧ tcpNameId n = nm ∧ LeavesCall n call
  /-- The SENDs and time limits on record are those that TCP took, in order. -/
  given : ∀ nm, givenOn (subLog nm (toHostLog (project steps))) =
    calls.flatMap (givenBy nm)
  /-- Right after each active OPEN answered with a name, no SYN between its sockets waits. -/
  quiet : ∀ place la lp ra rp data nm out,
    (.inl (.OpenActive place la lp ra rp, data), .inl (.Named nm, out)) ∈ calls →
    ∃ past later, steps = past ++ later ∧ OpenQuiet (log ++ past) nm (askedPair la ra lp rp)
  /-- A connection that refused a SET, named before the calls or by an OPEN of them, has on record what ended it. -/
  refused : ∀ pre post nm setting data why out,
    calls = pre ++ (.inl (.Set nm setting, data), .inl (.Refused why, out)) :: post →
    (tcpNameId nm ∈ names (toHostLog (project log)) ∨
      ∃ question octets, (question, .inl (.Named nm, octets)) ∈ pre) →
    Stopped (subLog (tcpNameId nm) (toHostLog (project (log ++ steps))))
  /-- The calls send nothing but the reset of an ABORT. -/
  sends : OnlyAborts (project steps)
  /-- The memory a place got on record came with a settlement that was done. -/
  fitted : ∀ e ∈ steps, ∀ slot memory, e.fitted slot = some memory →
    ∃ at_ : Usize, at_.val = slot ∧ (.inr (.inl (at_, some memory)), .inr (.inl true)) ∈ calls
  /-- A settlement that was done and came with memory is on record. -/
  fits : ∀ (at_ : Usize) memory, (.inr (.inl (at_, some memory)), .inr (.inl true)) ∈ calls →
    ∃ e ∈ steps, e.fitted at_.val = some memory

theorem CallsOnRecord.nil {log : List TcpSettleEv} : CallsOnRecord log [] [] :=
  ⟨fun _ _ _ here => (List.not_mem_nil here).elim, fun _ _ _ _ entry => (List.not_mem_nil entry).elim, fun _ => rfl,
    fun _ _ _ _ _ _ _ _ here => (List.not_mem_nil here).elim,
    fun pre _ _ _ _ _ _ is => (by cases pre <;> cases is), .nil,
    fun _ here => (List.not_mem_nil here).elim, fun _ _ here => (List.not_mem_nil here).elim⟩

/-- The SENDs on record are those that TCP took, in order. -/
theorem CallsOnRecord.sent {log calls steps} (on : CallsOnRecord log calls steps) (nm : Nat) :
    sendsOf (subLog nm (toHostLog (project steps))) =
      calls.flatMap (sentBy nm) := by
  rw [sendsOf_given, on.given, List.filterMap_flatMap]
  exact List.flatMap_congr fun call _ => (sentBy_given call).symm

/-- The time limits on record are those that TCP took, in order. -/
theorem CallsOnRecord.limits {log calls steps} (on : CallsOnRecord log calls steps) (nm : Nat) :
    limitsOf (subLog nm (toHostLog (project steps))) =
      calls.flatMap (limitsBy nm) := by
  rw [limitsOf, on.given, List.filterMap_flatMap]
  rfl

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem} {config : TcpHostConfig}
  {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32} {opens : Usize → Prop} {now : U64}
  {host last : Tcp M Bf Rn Rw Ow} {calls : Ran} {log : List TcpSettleEv} {events : List LayerEvSettle}

/-- One call more, before the others. -/
theorem CallsOnRecord.cons {next : Tcp M Bf Rn Rw Ow} {question : TcpSettleCall}
    {answer : TcpSettleAnswer} {es steps : List TcpSettleEv}
    (live : TcpRel mem laws config key cookieKey deviceMtu host log events)
    (after : TcpRel mem laws config key cookieKey deviceMtu next (log ++ es)
      (events ++ [.above (.call question), .up (.answer answer)]))
    (quiet : ∀ place la lp ra rp data nm out, question = .inl (.OpenActive place la lp ra rp, data) →
      answer = .inl (.Named nm, out) → OpenQuiet (log ++ es) nm (askedPair la ra lp rp))
    (sends : OnlyAborts (project es))
    (refused : ∀ nm setting data why out, question = .inl (.Set nm setting, data) → answer = .inl (.Refused why, out) →
      tcpNameId nm ∈ names (toHostLog (project log)) →
      Stopped (subLog (tcpNameId nm) (toHostLog (project log))))
    (rest : CallsOnRecord (log ++ es) calls steps) : CallsOnRecord log ((question, answer) :: calls) (es ++ steps) where
  opened call nm out here := by
    rw [project_append, toHostLog_append]
    rcases List.mem_cons.mp here with is | later
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj is
      obtain ⟨_, pair, opens, user, t, asked, reads, entry⟩ :=
        opened_entry live after (List.mem_singleton_self _)
      obtain rfl : _ = call := by simpa using asked
      exact ⟨pair, opens, user, t, reads, List.mem_append_left _ entry⟩
    · obtain ⟨pair, opens, user, t, reads, entry⟩ := rest.opened call nm out later
      exact ⟨pair, opens, user, t, reads, List.mem_append_right _ entry⟩
  left nm x t user entry is leaves := by
    rw [project_append, toHostLog_append] at entry
    rcases List.mem_append.mp entry with one | later
    · obtain ⟨n, call, data, out, asked, taken, named, left⟩ := left_entry live after one is leaves
      exact ⟨n, call, data, out, by simp_all, named, left⟩
    · obtain ⟨n, call, data, out, here, named, left⟩ := rest.left nm x t user later is leaves
      exact ⟨n, call, data, out, List.mem_cons_of_mem _ here, named, left⟩
  given nm := by
    rw [project_append, subLog_hostLog_append, givenOn_append,
      given_entry live after, rest.given, List.flatMap_cons]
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
      rw [project_append, toHostLog_append, Uniq.names_append, List.mem_append]
      rcases named with old | ⟨_, _, here⟩
      · exact .inl (.inl old)
      rcases List.mem_cons.mp here with is | later
      · obtain ⟨-, rfl⟩ := Prod.mk.inj is
        obtain ⟨_, _, _, _, _, _, _, entry⟩ := opened_entry live after (List.mem_singleton_self _)
        exact .inl (.inr (mem_names_of_conn_mem entry))
      · exact .inr ⟨_, _, later⟩
  sends := by rw [project_append]; exact sends.append rest.sends
  fitted e member slot memory gives := by
    rcases List.mem_append.mp member with one | later
    · obtain ⟨at_, is, rfl, rfl⟩ := fitted_entry live after one gives
      exact ⟨at_, is, .head _⟩
    · exact (rest.fitted e later slot memory gives).imp fun _ found => found.imp_right (.tail _)
  fits at_ memory here := by
    rcases List.mem_cons.mp here with is | later
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj is
      exact (entry_fitted live after).imp fun _ found => found.imp_left (List.mem_append_left _)
    · exact (rest.fits at_ memory later).imp fun _ found => found.imp_left (List.mem_append_right _)

/-- The calls of a step, before those of the rest. -/
private theorem CallsOnRecord.step {next : Tcp M Bf Rn Rw Ow} {one : Ran} {es steps : List TcpSettleEv}
    (live : TcpRel mem laws config key cookieKey deviceMtu host log events)
    (did : RowStep mem laws deviceMtu opens now host one next)
    (onward : TcpRan.Onward mem laws config key cookieKey deviceMtu now host log events one es next)
    (rest : CallsOnRecord (log ++ es) calls steps) : CallsOnRecord log (one ++ calls) (es ++ steps) := by
  cases did with
  | call _ _ ran =>
    exact .cons live onward.after
      (fun _ _ _ _ _ _ _ _ asked answered => by subst asked answered; exact .of_open live onward.after (open_active_ran ran))
      onward.sends (fun _ _ _ _ _ asked answered named => by subst asked answered; exact set_refused live named ran) rest
  | room _ =>
    obtain rfl := onward.none_ rfl
    simpa using rest
  | sent | received => exact .cons live onward.after nofun onward.sends nofun rest
  | refused asks => rcases asks with rfl | rfl <;> exact .cons live onward.after nofun onward.sends nofun rest

/-- The relation after the calls, with the entries that they added to TCP's log: none for no call. `CallsOnRecord` says
what the calls put on record. Text that waited through them counts its wait as before. A log that went on from `from_` on
the clock at `now` still does after them. -/
theorem CallsRan.stepped (ran : CallsRan mem deviceMtu opens now host calls last)
    (live : TcpRel mem laws config key cookieKey deviceMtu host log events) :
    ∃ steps, TcpRel mem laws config key cookieKey deviceMtu last (log ++ steps) (events ++ callEvents calls) ∧
      (calls = [] → steps = []) ∧ CallsOnRecord log calls steps ∧
      TextStood mem laws config key cookieKey deviceMtu host log last (log ++ steps) ∧
      ∀ from_, Stamped (openResolutionFormWithSettle config deviceMtu key cookieKey) from_ now log →
        Stamped (openResolutionFormWithSettle config deviceMtu key cookieKey) from_ now (log ++ steps) := by
  refine ran.walk live (P := fun host log events calls => ∃ steps,
    TcpRel mem laws config key cookieKey deviceMtu last (log ++ steps) (events ++ callEvents calls) ∧
      (calls = [] → steps = []) ∧ CallsOnRecord log calls steps ∧
      TextStood mem laws config key cookieKey deviceMtu host log last (log ++ steps) ∧
      ∀ from_, Stamped (openResolutionFormWithSettle config deviceMtu key cookieKey) from_ now log →
        Stamped (openResolutionFormWithSettle config deviceMtu key cookieKey) from_ now (log ++ steps))
    (fun live => ⟨[], by simpa [callEvents] using live, fun _ => rfl, .nil, .later .refl [],
      fun _ so_far => by simpa using so_far⟩)
    fun {_ _ _ _ _ es _} live did _ onward _ ⟨steps, after, none_, record, stood, stamped⟩ => ?_
  refine ⟨es ++ steps, ?_, fun is => ?_, .step live did onward record, ?_, fun from_ so_far => ?_⟩
  · simpa only [callEvents_append, List.append_assoc] using after
  · obtain ⟨one, more⟩ := List.append_eq_nil_iff.mp is
    rw [onward.none_ one, none_ more, List.nil_append]
  · simpa only [List.append_assoc] using onward.stood.trans onward.after stood
  · simpa only [List.append_assoc] using stamped from_ (so_far.grow onward.timed.1 onward.timed.2)

#print axioms CallsRan.stepped

end TcpTop
