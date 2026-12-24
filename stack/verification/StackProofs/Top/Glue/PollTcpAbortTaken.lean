import StackProofs.Top.Glue.PollTcpNamedNumbered
import StackProofs.Top.Glue.PollTcpHostRanNumbers
import StackProofs.Top.Glue.PollTcpSeated
import TcpLayer.Top.Join.AbortTaken
import TcpLayer.Top.Join.Unopened

/-! # The host calls on the row of an entry in use, read off the entry

The row has the generation the entry keeps (`TcpNamedNumbered`), and a row with generation 0 is CLOSED and
owes nothing. So an ABORT of the place that is taken is one of the connection the entry keeps, and a
settlement of the place of an entry that keeps none lets its row go. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpLayerTopJoin (NumbersWithin TcpSettleCall TcpSettleAnswer)

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {m : PublicModel p} {one two : p.TcpTable} {opens : Usize → Prop} {timed : Bool}
  {pre post : List (TcpSettleCall × TcpSettleAnswer)} {es : Slice sockets.TcpEntry} {e : sockets.TcpEntry}

theorem TcpTableLive.abort_taken (live : TcpTableLive p m one) (named : TcpNamedNumbered p.tcp one)
    {who : fictionet_interface_streams.tcp.TcpName} {data : Slice U8} {octets : List U8}
    (ran : TcpTableRanCalls p.tcp p.storage.tcpLayer m.base.mtu opens timed one (pre ++ post) two)
    (quiet : ∀ c ∈ pre, NumbersWithin (fun _ => False) c.1 c.2)
    (taken : (.inl (.Abort who, data), .inl (.Taken, octets)) ∈ pre)
    (read : p.tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref one.entries = ok es)
    (here : es[who.row]? = some e) (inUse : e.state = .Named) : e.opened = some who.generation := by
  obtain ⟨_, _, rel⟩ := live
  obtain ⟨first, rest, rfl⟩ := List.append_of_mem taken
  have calls := ran.1
  rw [List.append_assoc, List.cons_append] at calls
  obtain ⟨_, _, before, _, abort, _⟩ := calls.at_call
    ⟨fun _ _ _ _ same => nomatch same, fun _ _ _ same => nomatch same⟩
  obtain ⟨_, there⟩ := before.related rel
  obtain ⟨⟨_, _⟩, inner, abort⟩ := Library.bind_ok_inv abort
  obtain ⟨said, rfl⟩ := Library.ok_pair_inj abort
  cases Sum.inl.inj said
  obtain ⟨row, slot, open_, owned⟩ := TcpLayerTopJoin.abort_taken p.storage.tcpLayer (related_counted there) inner
  obtain ⟨old, held, same⟩ := before.heldBut rel (fun c mem => quiet c (List.mem_append_left _ mem)) _ row slot id
  have number := (named es read _ e old here inUse held).generation
  cases opened : e.opened with
  | none =>
    rw [opened] at number
    exact (open_ (there.unopened _ row slot (same.generation.trans number)).closed).elim
  | some _ =>
    rw [opened] at number
    exact congrArg some (number.symm.trans (same.generation.symm.trans owned.1))

theorem TcpTableLive.settled_unopened (live : TcpTableLive p m one) (named : TcpNamedNumbered p.tcp one)
    (seated : TcpSeated p.tcp one) {slot : Usize} {settled : Bool}
    (ran : TcpTableRanCalls p.tcp p.storage.tcpLayer m.base.mtu opens timed one
      (pre ++ [(.inr (.inl slot), .inr (.inl settled))]) two)
    (quiet : ∀ c ∈ pre, NumbersWithin (fun _ => False) c.1 c.2)
    (read : p.tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref one.entries = ok es)
    (here : es[slot]? = some e) (inUse : e.state = .Named) (unopened : e.opened = none) : settled = true := by
  obtain ⟨_, _, rel⟩ := live
  obtain ⟨_, _, before, _, settle, _⟩ := ran.1.at_call
    ⟨fun _ _ _ _ same => nomatch same, fun _ _ _ same => nomatch same⟩
  obtain ⟨_, there⟩ := before.related rel
  obtain ⟨⟨_, _⟩, inner, settle⟩ := Library.bind_ok_inv settle
  obtain ⟨said, rfl⟩ := Library.ok_pair_inj settle
  cases Sum.inl.inj (Sum.inr.inj said)
  obtain ⟨first, start⟩ := seated es read slot e here
  obtain ⟨row, held⟩ := before.seats rel slot first start
  obtain ⟨old, prior, same⟩ := before.heldBut rel quiet slot row held id
  have number := (named es read slot e old here inUse prior).generation
  rw [unopened] at number
  exact TcpLayerTopJoin.settle_unopened p.storage.tcpLayer inner held (there.unopened slot row held (same.generation.trans number))

end StackGlue.Poll
