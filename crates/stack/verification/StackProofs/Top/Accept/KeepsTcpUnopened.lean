import StackProofs.Top.Accept.KeepsTcpRan

/-! # The ledger after a call that opened nothing

A `listen` or a `connect` that TCP refused pulled reports, had OPENs refused and may have aborted the connection of its
row. It leaves the reports in the entries, and nothing else. The ledger is as it was, with the reports.

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpLayerTopJoin (NumbersWithin RowsHeldBut TcpSettleCall TcpSettleAnswer opensCall)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {o : Offsets} {s : Settings} {g told : Program} {r r' : Records}
  {calls : List (TcpSettleCall × TcpSettleAnswer)} {es es' : Slice sockets.TcpEntry}

/-- The TCP table after calls that left nothing in it but their reports. -/
theorem TcpTableOf.reported {set set' : p.Sockets} (table : TcpTableOf o s set g r)
    (read : p.tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref set.tcp.entries = ok es)
    (left : TcpTableAfter p.tcp set.tcp es calls set'.tcp es')
    (held : RowsHeldBut p.tcp.fictionet_layer_tcpmemoryMemoryInst (fun _ => False) set.tcp.host set'.tcp.host)
    (places : TcpPlaces s set'.tcp) (events : r'.tcpEvents = r.tcpEvents ++ tcpHostEvents calls)
    (unset : ∀ c ∈ calls, ∀ n setting data, c.1 ≠ .inl (.Set n setting, data))
    (over : ∀ {how} k nm, g.over k = some how → g.nm k = some nm →
      ConnectionNow o s r' nm fun _ log => OverAs how log)
    (shown : ShownReceivable o s g r')
    (ahead : ∀ k e nm, TcpNamed set k e → g.nm k = some nm →
      RunAhead p.tcp.fictionet_layer_tcpmemoryMemoryInst s.tcp r'.tcpLog set'.tcp.host nm (g.shown k).length e.shown.val) :
    TcpTableOf o s set' (g.reported (tcpHostEvents calls)) r' := by
  have at_ (row : U32) (e : sockets.TcpEntry) := tcpEntryAt_after (e := e) read left.read left.length
    (left.entry (UScalar.cast .Usize row))
  have named {k : sockets.TcpHandle} {e : sockets.TcpEntry} := tcpNamed_after (e := e) (at_ k.row)
  have keeps := fun (row : U32) e => tcpEntryAfterCalls_keeps (UScalar.cast .Usize row) e calls
  exact
    { tcps := fun k => (table.tcps k).trans
        ⟨fun ⟨e, was⟩ => ⟨_, named.2 ⟨e, was, rfl⟩⟩, fun ⟨_, now⟩ => (named.1 now).imp fun _ => And.left⟩
      tcpOnce := table.tcpOnce
      unheld := table.unheld
      tcpPlaces := places
      tcp := fun k _ now => by
        obtain ⟨e, was, rfl⟩ := named.1 now
        exact (table.tcp k e was).reported left.epoch (tcpHostEvents calls)
      leaving := fun row _ now is => by
        obtain ⟨e, was, rfl⟩ := (at_ row _).1 now
        obtain ⟨x, mem, on, had⟩ := table.leaving row e was ((keeps _ _).1.symm.trans is)
        exact ⟨x, mem, on, had.step held id⟩
      tcpRows := fun row _ now => by
        obtain ⟨e, was, rfl⟩ := (at_ row _).1 now
        rw [(keeps _ _).2.2.1]
        exact table.tcpRows row e was
      over
      shown
      ahead := fun k _ nm now has => by
        obtain ⟨e, was, rfl⟩ := named.1 now
        rw [(keeps _ _).2.2.2.2.2.2.2.2]
        exact ahead k e nm was has
      runs := fun k nm has => by
        rw [events, userCalls_append_tcpHostEvents]
        exact (table.runs k nm has).and_calls
          (noSetOn_hostCalls fun c mem n setting data is _ => unset c mem n setting data is) }

/-- **The step of the ledger for a call that opened nothing.** -/
theorem StandsWith.keeps_unopened {before after : p.State} {call : PublicCall p before after} {n : Nat}
    {m : PublicModel p} {step : Step} {tcpNow : Nat} {steps : List TcpLayerTopJoin.TcpSettleEv}
    {opens aborts : Usize → Prop} (stands : StandsWith codeOffsets s n before m g r)
    (reached : PublicReached p after (m.tcpRan steps calls)) (has : call.TcpCallsOf calls)
    (ran : TcpTableRanCalls p.tcp p.storage.tcpLayer m.base.mtu opens before.sockets.tcp calls after.sockets.tcp)
    (shown : StepOf call step)
    (tells : Tells codeOffsets s (r.and { tcpLog := steps, tcpEvents := tcpHostEvents calls })
      { tcpLog := steps, tcpEvents := tcpHostEvents calls } g told step)
    (clock : TcpClock g step tcpNow) (toldIs : told = g) (udp : after.sockets.udp = before.sockets.udp)
    (read : p.tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref before.sockets.tcp.entries = ok es)
    (left : TcpTableAfter p.tcp before.sockets.tcp es calls after.sockets.tcp es')
    (unopened : ∀ c ∈ calls, ∃ slot, TcpUnopened (opensCall · = true) slot (aborts slot) c) :
    ProgramOf codeOffsets s after
      (told.after codeOffsets s step (r.and { tcpLog := steps, tcpEvents := tcpHostEvents calls })
        { tcpLog := steps, tcpEvents := tcpHostEvents calls } tcpNow)
      (r.and { tcpLog := steps, tcpEvents := tcpHostEvents calls }) := by
  subst toldIs
  have quiet : ∀ c ∈ calls, NumbersWithin (fun _ => False) c.1 c.2 := fun c mem =>
    let ⟨_, unopened⟩ := unopened c mem
    unopened.numbers
  have places := stands.program.tcpPlaces
  obtain ⟨-, ⟨_, again, length⟩, -⟩ := id places
  cases Library.ok_inj (read.symm.trans again)
  have unread : ∀ who count data answer, (.inl (.ReceiveRead who count, data), answer) ∉ calls := fun _ _ _ _ mem => by
    obtain ⟨_, unopened⟩ := unopened _ mem
    cases unopened with
    | refused opening => cases opening
  exact stands.keeps_tcp has shown tells clock udp ran.2.2 (.refl _) (stands.program.tcpTable.reported read left
    (stands.reached.tcpLive.heldBut_of ran quiet) (places.ran ran ⟨es', left.read, left.length.trans length⟩) rfl
    (fun c mem => let ⟨_, unopened⟩ := unopened c mem; unopened.not_set)
    (fun _ _ over has => stands.over_after reached ran rfl rfl over has)
    (fun k => stands.shown_after reached ran rfl rfl (k := k) (taken := [])
      (fun _ _ c mem => (quiet c mem).mono fun _ => False.elim)
      fun _ _ => gave_nothing fun _ _ _ _ mem => (unread _ _ _ _ mem).elim)
    fun k e nm named has => (stands.program.ahead k e nm named has).ran stands.reached.tcpLive stands.holds ran
      (List.prefix_append _ _) fun _ _ _ _ mem => (unread _ _ _ _ mem).elim)

#print axioms TcpTableOf.reported
#print axioms StandsWith.keeps_unopened

end StackAccept
