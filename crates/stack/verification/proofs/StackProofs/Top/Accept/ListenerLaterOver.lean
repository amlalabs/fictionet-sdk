import StackProofs.Top.Accept.TcpRecordAfter
import StackProofs.Top.Glue.PollPublicTcpSplitSendInterleavingsHost
import TcpLayer.Top.Calls.SameButReports

/-! # What the records say of the end of a connection, before and after later steps

`a` is a state with the records `r`, and `b` a later one with `r.and more`.

* `StandsWith.over_later`, `StandsWith.ended_later`: a connection that is over, or that its user ended, is so later, whatever
  the steps did to its row (`NameKept`).
* `StandsWith.over_earlier`: one that is over later was over before, where the steps left the state of its row (`TcpRowSendKept`).

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_streams.tcp (TcpName)
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {a b : p.State} {s : Settings} {n n' : Nat} {m m' : PublicModel p} {g g' : Program}
  {r more : Records} {nm : TcpName}

local notation "TcpMem" => p.tcp.fictionet_layer_tcpmemoryMemoryInst

/-- What the host leaves of each connection on record. -/
def NamesKept (s : Settings) (r : Records) (a b : p.State) : Prop :=
  ∀ nm : TcpName, tcpNameId nm ∈ names (toHostLog (TcpLayerTopJoin.project r.tcpLog)) →
    TcpTop.NameKept TcpMem (tcpAtMtu a.sockets.tcp.host s.mtu) (tcpAtMtu b.sockets.tcp.host s.mtu) nm

theorem StandsWith.over_later (stands : StandsWith codeOffsets s n a m g r)
    (later : StandsWith codeOffsets s n' b m' g' (r.and more))
    (kept : NamesKept s r a b) (over : Over codeOffsets s r nm) :
    Over codeOffsets s (r.and more) nm := by
  obtain ⟨cs, c, clog, named, reads, now, -, over⟩ := over
  rw [tcpHost_code, codeOffsets_cookie] at reads
  exact connectionNow_of_log (TcpTop.unheld_connectionLog (tcpRel_of_reached later.reached later.records later.holds)
    (named_after rfl named)
    ((kept nm named).closed (.of_reading (tcpRel_of_reached stands.reached stands.records stands.holds) reads now over)))

theorem StandsWith.ended_later (stands : StandsWith codeOffsets s n a m g r)
    (later : StandsWith codeOffsets s n' b m' g' (r.and more))
    (kept : NamesKept s r a b)
    (over : ConnectionNow codeOffsets s r nm fun _ log => ended (proj (entries log)) = true ∨ userEnded log = true) :
    ConnectionNow codeOffsets s (r.and more) nm fun _ log => ended (proj (entries log)) = true ∨ userEnded log = true := by
  obtain ⟨cs, c, clog, named, reads, now, -, over⟩ := over
  rw [tcpHost_code, codeOffsets_cookie] at reads
  exact connectionNow_of_log (((kept nm named).shut (.of_reading (tcpRel_of_reached stands.reached stands.records stands.holds)
    reads now over)).log (tcpRel_of_reached later.reached later.records later.holds) (named_after rfl named))

/-- A row that only owes other reports is the same connection. -/
theorem _root_.TcpTop.SameButReports.sendKept {a b : p.TcpTable} {slot : Usize}
    (same : TcpTop.SameButReports TcpMem slot a.host b.host) (sized : StackEffect.TcpTableSized p.tcp a) :
    TcpRowSendKept TcpMem slot a.host b.host := fun _ read => by
  obtain ⟨_, _, counted, -⟩ := sized
  obtain ⟨_, _, read', now⟩ := same.row counted
  cases Library.ok_inj (read.symm.trans read')
  exact ⟨_, now, by constructor <;> intros <;> rfl⟩

theorem StandsWith.over_earlier (stands : StandsWith codeOffsets s n a m g r)
    (later : StandsWith codeOffsets s n' b m' g' (r.and more)) {h : sockets.TcpHandle} (has : g.nm h = some nm)
    (same : TcpRowSendKept TcpMem nm.row a.sockets.tcp.host b.sockets.tcp.host)
    (over : Over codeOffsets s (r.and more) nm) : Over codeOffsets s r nm := by
  obtain ⟨cs, c, clog, -, reads, now, -, over⟩ := over
  rw [tcpHost_code, codeOffsets_cookie] at reads
  have rel := tcpRel_of_reached stands.reached stands.records stands.holds
  have closed := TcpTop.NameClosed.of_reading (tcpRel_of_reached later.reached later.records later.holds) reads now over
  obtain ⟨numbered, row, read, owned⟩ := stands.program.row_owns stands.table has
  refine connectionNow_of_log (TcpTop.unheld_connectionLog rel (TcpTop.row_named rel read owned.1 numbered)
    fun old ⟨_, _, _, read⟩ named => ?_)
  obtain ⟨now, next, kept⟩ := same old read
  obtain ⟨_, _, counted', -⟩ := later.table.seated.sized
  have later := TcpLayerTopJoin.slotSome_of_read (s := tcpAtMtu b.sockets.tcp.host s.mtu) p.storage.tcpLayer ⟨_, counted'⟩ next
  exact kept.state.symm.trans (closed now later (kept.generation.trans named))

end StackAccept
