import StackProofs.Top.Glue.PollTcpAbortTaken
import StackProofs.Top.Glue.PollTcpOpenRefusedCalls
import TcpLayer.Top.Calls.ResetsKept
import TcpLayer.Top.Wake.SettleClears

/-! # Host calls that opened nothing queue no reset

Nor does a setting, the settlement of a row that was not opened, or the first LISTEN on it, since that row owes none. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer LayerEvSettle opensCall)

set_option autoImplicit false

namespace StackGlue.Poll

section

variable {TM B G C O : Type} {mem : fictionet_layer_tcp.memory.Memory TM B G C O} {laws : TcpLayerTopInv.TcpStorageLaws mem}
  {config : TcpProtoSpec.HostCalls.TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {opens : Usize → Prop} {now : U64} {host last : fictionet_layer_tcp.Tcp TM B G C O}
  {calls : List (TcpSettleCall × TcpSettleAnswer)} {log : List TcpLayerTopJoin.TcpSettleEv} {events : List LayerEvSettle}

theorem TcpHostRan.owed_len (ran : TcpHostRan mem laws deviceMtu opens now host calls last)
    (live : TcpLayerTopJoin.OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu host log events)
    (quiet : ∀ c ∈ calls, (∃ slot aborts, TcpUnopened (opensCall · = true) slot aborts c) ∨
      ∃ nm setting answer, c = (.inl (.Set nm setting, tcpNoOctets), .inl (answer, []))) :
    last.owed_len = host.owed_len := by
  induction ran generalizing log events with
  | nil => rfl
  | call admitted _ ran _ ih =>
    obtain ⟨_, _, after⟩ := related_call live admitted ran
    refine (ih after fun c more => quiet c (List.mem_cons_of_mem _ more)).trans ?_
    obtain ⟨_, _, first⟩ | ⟨_, _, _, is⟩ := quiet _ List.mem_cons_self
    · cases first <;> obtain ⟨⟨_, _⟩, inner, ran⟩ := Library.bind_ok_inv ran <;> obtain ⟨is, rfl⟩ := Library.ok_pair_inj ran
      · exact (TcpTop.OpenKeeps.of_pull laws (related_counted live) inner).owed_len
      · cases is
        exact TcpTop.open_refused_owed_len live ‹_› inner
      · exact TcpTop.abort_owed_len inner
    · cases is
      obtain ⟨⟨_, _⟩, inner, ran⟩ := Library.bind_ok_inv ran
      obtain ⟨-, rfl⟩ := Library.ok_pair_inj ran
      exact TcpTop.set_owed_len inner
  | rows same _ ih => exact ih (openResolutionRelWithSettle_of_rowsAgree same live) quiet
  | room held _ ih => exact ih (live.of_rowsHeld held) quiet
  | sent | received => obtain ⟨_, _, first⟩ | ⟨_, _, _, is⟩ := quiet _ List.mem_cons_self <;> [cases first; cases is]

end

variable {p : PublicProfile} {m : PublicModel p} {one two : p.TcpTable} {opens : Usize → Prop}
  {pre : List (TcpSettleCall × TcpSettleAnswer)} {es : Slice sockets.TcpEntry} {e : sockets.TcpEntry}

theorem TcpTableLive.owed_len_unopened (live : TcpTableLive p m one) (named : TcpNamedNumbered p.tcp one)
    (seated : TcpSeated p.tcp one) {slot : Usize} {atOpen settled : Bool}
    (ran : TcpTableRanCalls p.tcp p.storage.tcpLayer m.base.mtu opens one
      (pre ++ [(.inr (.inl (slot, StackEffect.settleSizes atOpen)), .inr (.inl settled))]) two)
    (quiet : ∀ c ∈ pre, ∃ slot aborts, TcpUnopened (opensCall · = true) slot aborts c)
    (read : p.tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref one.entries = ok es)
    (here : es[slot]? = some e) (inUse : e.state = .Named) (unopened : e.opened = none) :
    two.host.owed_len = one.host.owed_len := by
  obtain ⟨_, _, _, _, before, -, settle, ⟨_, after⟩, held, unopened⟩ := live.settles_unopened named seated ran
    (fun c mem => have ⟨_, _, quiet⟩ := quiet c mem; quiet.numbers) read here inUse unopened
  obtain ⟨_, _, rfl⟩ := (TcpTop.settle_clears p.storage.tcpLayer (held.imp fun _ held => held.1)
    (fun _ again _ => .inl (TcpLayerTopJoin.SlotSome.unique held again ▸ unopened.reset)) settle).host
  obtain ⟨_, _, rel⟩ := live
  exact (congrArg (·.owed_len) after).trans (before.owed_len rel fun c mem => .inl (quiet c mem))

/-- The first LISTEN of a socket. -/
theorem TcpTableLive.owed_len_listen (live : TcpTableLive p m one) (named : TcpNamedNumbered p.tcp one)
    (seated : TcpSeated p.tcp one) {h : sockets.TcpHandle} {slot : Usize} {endpoint : sockets.ListenEndpoint}
    (run : sockets.tcp_calls.TcpSockets.listen p.tcp one h endpoint = ok (.Ok (), two))
    (row : sockets.tcp.TcpSockets.row_of p.tcp one h = ok (.Ok slot))
    (read : p.tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref one.entries = ok es)
    (here : es[slot]? = some e) (inUse : e.state = .Named) (unopened : e.opened = none) :
    two.host.owed_len = one.host.owed_len := by
  have laws := p.storage.tcpLayer
  obtain ⟨_, asks, ran⟩ := public_tcp_listen_calls (laws := laws) (mtu := m.base.mtu) (opens := fun _ => True) laws.rows
    (fun _ _ => trivial) run
  obtain ⟨-, -, -, -, _, _, _, _, pre, _, again, -, -, -, -, -, -, -, rfl, first, sets, -⟩ :=
    public_tcp_listen_ok_entries p.storage.tcpEntries run asks read
  cases Library.ok_inj (row.symm.trans again)
  have quiet : ∀ c ∈ pre, ∃ slot aborts, TcpUnopened (opensCall · = true) slot aborts c := fun c mem => ⟨_, _,
    tcpUnopened_iff.mpr ((first c mem).imp_right (.imp_left fun ⟨e, is⟩ => ⟨_, e, rfl, is⟩))⟩
  have calls := ran.1
  rw [List.append_assoc, List.singleton_append] at calls
  obtain ⟨mid, _, _, before, admitted, opened, after⟩ := calls.at_call (by constructor <;> nofun)
  obtain ⟨_, held, over⟩ := live.still_unopened named seated before
    (fun c mem => have ⟨_, _, quiet⟩ := quiet c mem; quiet.numbers) read here inUse unopened
  obtain ⟨_, _, rel⟩ := live
  obtain ⟨_, there⟩ := before.related rel
  obtain ⟨_, _, next⟩ := related_call there admitted opened
  obtain ⟨⟨_, _⟩, inner, opened⟩ := Library.bind_ok_inv opened
  obtain ⟨-, rfl⟩ := Library.ok_pair_inj opened
  exact (after.owed_len next fun c mem => .inr ⟨_, sets c mem⟩).trans <|
    (TcpTop.open_passive_owed_len laws (related_counted there)
      (fun _ again => TcpLayerTopJoin.SlotSome.unique held again ▸ over.reset) inner).trans <|
    before.owed_len rel fun c mem => .inl (quiet c mem)

end StackGlue.Poll
