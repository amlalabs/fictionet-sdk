import StackProofs.Top.Accept.TcpRecordAfter

/-! # A TCP table on the way through a call

`accept` writes in a table that already has the row it added. `TcpTableFrom`: TCP's theorem speaks of such a table, on a
log that goes on from the one on record.

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll
open StackAcceptJoin (HoldsSettings)

variable {p : PublicProfile} {before : p.State} {o : Offsets} {s : Settings} {n : Nat} {m : PublicModel p} {g : Program}
  {r : Records} {one two : p.TcpTable}

/-- TCP's theorem speaks of the table, on a log that goes on from the one on record. -/
def TcpTableFrom (p : PublicProfile) (s : Settings) (r : Records) (table : p.TcpTable) : Prop :=
  ∃ more events, TcpTop.TcpRel p.tcp.fictionet_layer_tcpmemoryMemoryInst p.storage.tcpLayer s.tcp s.tcpKey s.cookieKey
    s.mtu (tcpAtMtu table.host s.mtu) (r.tcpLog ++ more) events

theorem StandsWith.tableFrom (stands : StandsWith o s n before m g r) : TcpTableFrom p s r before.sockets.tcp :=
  ⟨[], _, (List.append_nil r.tcpLog).symm ▸ tcpRel_of_reached stands.reached stands.records stands.holds⟩

theorem TcpTableFrom.live (from_ : TcpTableFrom p s r one) (holds : HoldsSettings s m) : TcpTableLive p m one := by
  obtain ⟨_, _, rel⟩ := from_
  rw [holds.tcp, holds.tcpKey, holds.cookieKey, holds.mtu] at rel
  exact ⟨_, _, rel⟩

theorem TcpTableFrom.grown (from_ : TcpTableFrom p s r one) {more : Bool}
    (grown : StackEffect.TcpTableGrown p.tcp one two more) : TcpTableFrom p s r two :=
  from_.imp fun _ => Exists.imp fun _ => grown.related

theorem TcpTableFrom.ran (from_ : TcpTableFrom p s r one) (holds : HoldsSettings s m) {opens : Usize → Prop}
    {calls : List (TcpSettleCall × TcpSettleAnswer)}
    (ran : TcpTableRanCalls p.tcp p.storage.tcpLayer m.base.mtu opens one calls two) : TcpTableFrom p s r two := by
  obtain ⟨_, _, rel⟩ := from_
  obtain ⟨_, after⟩ := (ran_at holds ran).related rel
  exact ⟨_, _, List.append_assoc .. ▸ after⟩

end StackAccept
