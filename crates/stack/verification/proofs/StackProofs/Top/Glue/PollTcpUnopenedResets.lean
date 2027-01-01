import StackProofs.Top.Glue.PollTcpAbortTaken
import StackProofs.Top.Glue.PollTcpOpenRefusedCalls
import TcpLayer.Top.Calls.ResetsKept
import TcpLayer.Top.Wake.SettleClears

/-! # Host calls that opened nothing queue no reset

Nor does a setting, the settlement of a row that was not opened, or the first LISTEN on it, since that row owes none. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpLayerTopInv (SlotSome)
open TcpLayerTopJoin (NumbersKept OpensWithin RowsHeldBut TcpSettleCall TcpSettleAnswer LayerEvSettle opensCall)

set_option autoImplicit false

namespace StackGlue.Poll

section

variable {TM B G C O : Type} {mem : fictionet_layer_tcp.memory.Memory TM B G C O} {laws : TcpLayerTopInv.TcpStorageLaws mem}
  {config : TcpProtoSpec.HostCalls.TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {opens : Usize → Prop} {now : U64} {host last : fictionet_layer_tcp.Tcp TM B G C O}
  {calls : List (TcpSettleCall × TcpSettleAnswer)} {log : List TcpLayerTopJoin.TcpSettleEv} {events : List LayerEvSettle}

/-- A call that queues no reset: it opened nothing, it is a setting, or it settles a row that was not opened. -/
inductive TcpQueuesNone (unopened : Usize → Prop) : TcpSettleCall × TcpSettleAnswer → Prop
  | first {slot aborts c} (is : TcpUnopened (opensCall · = true) slot aborts c) : TcpQueuesNone unopened c
  | set {nm setting answer} : TcpQueuesNone unopened (.inl (.Set nm setting, tcpNoOctets), .inl (answer, []))
  | settle {slot sizes did} (is : unopened slot) : TcpQueuesNone unopened (.inr (.inl (slot, sizes)), .inr (.inl did))

theorem TcpHostRan.owed_len (ran : TcpHostRan mem laws deviceMtu opens now host calls last)
    (live : TcpLayerTopJoin.OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu host log events)
    {unopened : Usize → Prop}
    (zero : ∀ slot, unopened slot → ∀ row, SlotSome mem host slot row → row.generation = 0#u64)
    (quiet : ∀ c ∈ calls, TcpQueuesNone unopened c) : last.owed_len = host.owed_len := by
  let Zero := fun (host : fictionet_layer_tcp.Tcp TM B G C O) =>
    ∀ slot, unopened slot → ∀ row, SlotSome mem host slot row → row.generation = 0#u64
  have still {a b} (kept : NumbersKept mem (fun _ => False) a b) (zero : Zero a) : Zero b :=
    fun slot is _ held => kept.zero id (zero slot is) held
  refine (ran.each (R := fun a b => Zero a → Zero b ∧ b.owed_len = a.owed_len) live
    (fun first then_ zero => have ⟨mid, one⟩ := first zero; (then_ mid).imp_right (·.trans one))
    (fun kept same zero => ⟨still kept.numbers zero, same⟩) (fun here live run zero => ?_) zero).2
  have counted := related_counted live
  cases quiet _ here with
  | first is =>
    refine ⟨still (RowsHeldBut.of_call laws counted run is.numbers).kept zero, ?_⟩
    cases is <;> obtain ⟨⟨_, _⟩, inner, run⟩ := Library.bind_ok_inv run <;> obtain ⟨is, rfl⟩ := Library.ok_pair_inj run
    · exact (TcpTop.OpenKeeps.of_pull laws counted inner).owed_len
    · cases is
      exact TcpTop.open_refused_owed_len live ‹_› inner
    · exact TcpTop.abort_owed_len inner
  | set =>
    refine ⟨still (RowsHeldBut.of_call laws counted run (OpensWithin.numbers (by exact nofun) _)).kept zero, ?_⟩
    obtain ⟨⟨_, _⟩, inner, run⟩ := Library.bind_ok_inv run
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
    exact TcpTop.set_owed_len inner
  | settle is =>
    refine ⟨still (TcpLayerTopJoin.call_numbers laws counted run nofun) zero, ?_⟩
    obtain ⟨⟨_, _⟩, inner, run⟩ := Library.bind_ok_inv run
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
    obtain ⟨_, _, rfl⟩ := (TcpTop.settle_clears laws counted
      (fun row held _ => .inl (live.unopened _ row held (zero _ is row held)).reset) inner).host
    rfl

end

variable {p : PublicProfile} {m : PublicModel p} {one two : p.TcpTable} {opens : Usize → Prop}
  {calls : List (TcpSettleCall × TcpSettleAnswer)} {es : Slice sockets.TcpEntry} {e : sockets.TcpEntry}

/-- The calls that settle the row of an entry that keeps no connection. -/
theorem TcpTableLive.owed_len_unopened (live : TcpTableLive p m one) (named : TcpNamedNumbered p.tcp one) {slot : Usize}
    (ran : TcpTableRanCalls p.tcp p.storage.tcpLayer m.base.mtu opens one calls two)
    (quiet : ∀ c ∈ calls, TcpQueuesNone (· = slot) c)
    (read : p.tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref one.entries = ok es)
    (here : es[slot]? = some e) (inUse : e.state = .Named) (unopened : e.opened = none) :
    two.host.owed_len = one.host.owed_len := by
  obtain ⟨_, _, rel⟩ := live
  refine ran.1.owed_len rel (fun _ is row held => ?_) quiet
  cases is
  exact named.unopened read here inUse unopened held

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
  have quiet : ∀ c ∈ pre, TcpUnopened (opensCall · = true) slot True c := fun c mem =>
    tcpUnopened_iff.mpr ((first c mem).imp_right (.imp_left fun ⟨e, is⟩ => ⟨_, e, rfl, is⟩))
  have calls := ran.1
  rw [List.append_assoc, List.singleton_append] at calls
  obtain ⟨mid, _, _, before, admitted, opened, after⟩ := calls.at_call (by constructor <;> nofun)
  obtain ⟨_, held, over⟩ := live.still_unopened named seated before
    (fun c mem => (quiet c mem).unnamed) read here inUse unopened
  obtain ⟨_, _, rel⟩ := live
  obtain ⟨_, there⟩ := before.related rel
  obtain ⟨_, _, next⟩ := related_call there admitted opened
  obtain ⟨⟨_, _⟩, inner, opened⟩ := Library.bind_ok_inv opened
  obtain ⟨-, rfl⟩ := Library.ok_pair_inj opened
  exact (after.owed_len (unopened := fun _ => False) next nofun fun c mem => by
      obtain ⟨_, _, is⟩ := sets c mem; exact is ▸ .set).trans <|
    (TcpTop.open_passive_owed_len laws (related_counted there)
      (fun _ again => TcpLayerTopJoin.SlotSome.unique held again ▸ over.reset) inner).trans <|
    before.owed_len (unopened := fun _ => False) rel nofun fun c mem => .first (quiet c mem)

end StackGlue.Poll
