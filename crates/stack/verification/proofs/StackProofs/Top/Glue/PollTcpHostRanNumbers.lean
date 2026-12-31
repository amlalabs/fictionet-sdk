import StackProofs.Top.Glue.PollReturnsTcpHost
import StackProofs.Top.Glue.PollTcpHeldFor
import StackProofs.Top.Glue.PollTcpHostRanNames
import StackProofs.Top.Glue.PollTcpRowsAgree
import TcpLayer.Top.Join.NumbersKept
import TcpLayer.Top.Join.RowsHeldRel
import TcpLayer.Top.Join.HoldersInPlace
import TcpLayer.Top.Join.ListenEmptySteps
import TcpLayer.Top.Join.SeatsKept
import TcpLayer.Top.Join.Unopened

/-! # The host calls of one call on the table change who holds no row but those they open, release or settle

`TcpHostRan.heldBut` reads it off the calls and their answers, so a refused OPEN or RELEASE changes nothing.
`TcpHostRan.held`: the row of a place such a call does not touch, after the list.
`TcpHostRan.opened` is the other half: the row an OPEN was answered for is held for the name after the
list, where no later call changes who holds it. `TcpHostRan.seats`: no call takes a row out of its place, and
`TcpHostRan.settled_row`: only a row that is there is settled.
`TcpHostRan.listens`: none queues something to send on a row in LISTEN. -/

open Aeneas Aeneas.Std Result fictionet_core
open TcpLayerTopInv (SlotSome)
open TcpLayerTopJoin (HeldAs ListensEmpty NumbersWithin OpensWithin RowsHeldBut RowsKept HoldersKept RunsKept SeatsKept TcpSettleCall TcpSettleAnswer LayerEvSettle slotSome_of_read)

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM B G C O : Type}

section

variable {mem : fictionet_layer_tcp.memory.Memory TM B G C O} {laws : TcpLayerTopInv.TcpStorageLaws mem}
  {config : TcpProtoSpec.HostCalls.TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {opens but : Usize → Prop} {now : U64}
    {host last : fictionet_layer_tcp.Tcp TM B G C O}
  {calls : List (TcpSettleCall × TcpSettleAnswer)}

local notation "Related" => TcpLayerTopJoin.OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu

theorem related_counted {log : List TcpLayerTopJoin.TcpSettleEv} {events : List LayerEvSettle}
    (live : Related host log events) :
    ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count host.rows = ok n := by
  obtain ⟨_, _, top, _⟩ := live
  obtain ⟨_, _, rows, _, _⟩ := top.witness
  obtain ⟨n, count, _⟩ := rows.1.count_ok
  exact ⟨n, count⟩

/-- Each call of the list asks for rows of `opens` alone. -/
theorem TcpHostRan.within (ran : TcpHostRan mem laws deviceMtu opens now host calls last) :
    ∀ c ∈ calls, NumbersWithin opens c.1 c.2 := by
  induction ran with
  | nil => exact List.forall_mem_nil _
  | call _ within _ _ ih => exact List.forall_mem_cons.mpr ⟨within.numbers _, ih⟩
  | rows _ _ ih | room _ _ ih => exact ih
  | sent _ _ _ _ _ ih | received _ _ _ _ _ _ ih =>
    refine List.forall_mem_cons.mpr ⟨OpensWithin.numbers ?_ _, ih⟩
    intro _ held
    cases held

theorem TcpHostRan.heldBut (ran : TcpHostRan mem laws deviceMtu opens now host calls last)
    {log : List TcpLayerTopJoin.TcpSettleEv} {events : List LayerEvSettle} (live : Related host log events)
    (within : ∀ c ∈ calls, NumbersWithin but c.1 c.2) : RowsHeldBut mem but host last := by
  induction ran generalizing log events with
  | nil host => exact (RowsKept.refl (opens := fun _ => False) host).holders.heldBut
  | call admitted _ ran _ ih =>
    obtain ⟨_, _, after⟩ := related_call live admitted ran
    exact (RowsHeldBut.of_call laws (related_counted live) ran (within _ List.mem_cons_self)).trans
      (ih after fun c more => within c (List.mem_cons_of_mem _ more))
  | rows same _ ih =>
    exact (RowsKept.of_reads same.count fun i => .inl (same.row i)).holders.heldBut.trans
      (ih (openResolutionRelWithSettle_of_rowsAgree same live) within)
  | room held _ ih => exact (RowsKept.of_rowsHeld held).holders.heldBut.trans (ih (live.of_rowsHeld held) within)
  | sent place owned ran written _ ih =>
    obtain ⟨_, after, -⟩ := TcpLayerTopJoin.send_in_place_open _ _ live place owned ran written
    exact (RowsKept.of_write laws place rfl (.of_waiter
      (TcpEffect.send_written_urgent_keeps_waiter ran))).holders.heldBut.trans
      (ih after fun c more => within c (List.mem_cons_of_mem _ more))
  | @received _ _ _ _ data _ _ _ _ place owned some_ held consumed _ ih =>
    obtain ⟨_, after, -⟩ := TcpLayerTopJoin.consume_in_place_open _ live data place owned some_ held consumed
    exact (HoldersKept.of_consume laws place consumed rfl).heldBut.trans
      (ih after fun c more => within c (List.mem_cons_of_mem _ more))

theorem TcpHostRan.seats (ran : TcpHostRan mem laws deviceMtu opens now host calls last)
    {log : List TcpLayerTopJoin.TcpSettleEv} {events : List LayerEvSettle} (live : Related host log events) :
    SeatsKept mem host last := by
  induction ran generalizing log events with
  | nil host => exact (HoldersKept.refl host).seats
  | call admitted _ ran _ ih =>
    obtain ⟨_, _, after⟩ := related_call live admitted ran
    exact (SeatsKept.of_call laws (related_counted live) ran).trans (ih after)
  | rows same _ ih =>
    exact (RowsKept.of_reads same.count fun i => .inl (same.row i)).seats.trans
      (ih (openResolutionRelWithSettle_of_rowsAgree same live))
  | room held _ ih => exact (RowsKept.of_rowsHeld held).seats.trans (ih (live.of_rowsHeld held))
  | sent place owned ran written _ ih =>
    obtain ⟨_, after, -⟩ := TcpLayerTopJoin.send_in_place_open _ _ live place owned ran written
    exact (RunsKept.of_send_written laws place ran rfl).holders.seats.trans (ih after)
  | @received _ _ _ _ data _ _ _ _ place owned some_ held consumed _ ih =>
    obtain ⟨_, after, -⟩ := TcpLayerTopJoin.consume_in_place_open _ live data place owned some_ held consumed
    exact (HoldersKept.of_consume laws place consumed rfl).seats.trans (ih after)

theorem TcpHostRan.listens (ran : TcpHostRan mem laws deviceMtu opens now host calls last)
    {log : List TcpLayerTopJoin.TcpSettleEv} {events : List LayerEvSettle} (live : Related host log events)
    (empty : ListensEmpty mem host) : ListensEmpty mem last := by
  induction ran generalizing log events with
  | nil => exact empty
  | call admitted _ ran _ ih =>
    obtain ⟨_, _, after⟩ := related_call live admitted ran
    exact ih after (empty.of_step laws (related_counted live) ran)
  | rows same _ ih =>
    exact ih (openResolutionRelWithSettle_of_rowsAgree same live)
      (empty.of_holders (RowsKept.of_reads same.count fun i => .inl (same.row i)).holders)
  | room held _ ih => exact ih (live.of_rowsHeld held) (empty.of_holders (RowsKept.of_rowsHeld held).holders)
  | sent place owned ran written _ ih =>
    obtain ⟨_, after, -⟩ := TcpLayerTopJoin.send_in_place_open _ _ live place owned ran written
    exact ih after (empty.of_holders (RunsKept.of_send_written laws place ran rfl).holders)
  | @received _ _ _ _ data _ _ _ _ place owned some_ held consumed _ ih =>
    obtain ⟨_, after, -⟩ := TcpLayerTopJoin.consume_in_place_open _ live data place owned some_ held consumed
    exact ih after (empty.of_holders (.of_consume laws place consumed rfl))

/-- The row of a place where no call changes who holds it, after the list. -/
theorem TcpHostRan.held (ran : TcpHostRan mem laws deviceMtu opens now host calls last)
    {log : List TcpLayerTopJoin.TcpSettleEv} {events : List LayerEvSettle} (live : Related host log events)
    {place : Usize} (within : ∀ c ∈ calls, NumbersWithin (· ≠ place) c.1 c.2) {old : fictionet_layer_tcp.conn.Conn B G}
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row host.rows place = ok (some old)) :
    ∃ row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row last.rows place = ok (some row) ∧
      HeldAs old row := by
  have prior := slotSome_of_read laws (related_counted live) read
  obtain ⟨row, slot⟩ := (ran.seats live).row place old prior
  obtain ⟨was, there, held⟩ := ran.heldBut live within place row slot fun ne => ne rfl
  obtain rfl := TcpLayerTopJoin.SlotSome.unique there prior
  exact ⟨row, slot.choose_spec.2.2, held⟩

/-- The list split at a call that is neither a SEND nor a RECEIVE. -/
theorem TcpHostRan.at_call {question : TcpSettleCall} {answer : TcpSettleAnswer}
    (plain : (∀ nm n u data, question ≠ .inl (.SendWritten nm n u, data)) ∧
      ∀ nm n data, question ≠ .inl (.ReceiveRead nm n, data)) {pre post : List (TcpSettleCall × TcpSettleAnswer)}
    (ran : TcpHostRan mem laws deviceMtu opens now host (pre ++ (question, answer) :: post) last) :
    ∃ mid next memoryOf, TcpHostRan mem laws deviceMtu opens now host pre mid ∧
      (TcpLayerTopJoin.tcpHostApiWithSettleOn mem memoryOf deviceMtu).admits mid question ∧
      (TcpLayerTopJoin.tcpHostApiWithSettleOn mem memoryOf deviceMtu).call mid now question = ok (answer, next) ∧
      TcpHostRan mem laws deviceMtu opens now next post last := by
  generalize all : pre ++ (question, answer) :: post = calls at ran
  induction ran generalizing pre with
  | nil => simp at all
  | @call host next _ _ _ _ _ admitted within ran rest ih =>
    cases pre with
    | nil =>
      obtain ⟨head, rfl⟩ := List.cons.inj all
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj head
      exact ⟨host, next, _, .nil host, admitted, ran, rest⟩
    | cons _ _ =>
      obtain ⟨rfl, same⟩ := List.cons.inj all
      obtain ⟨mid, next, _, first, found⟩ := ih same
      exact ⟨mid, next, _, .call admitted within ran first, found⟩
  | rows same _ ih =>
    obtain ⟨mid, next, _, first, found⟩ := ih all
    exact ⟨mid, next, _, .rows same first, found⟩
  | room held _ ih =>
    obtain ⟨mid, next, _, first, found⟩ := ih all
    exact ⟨mid, next, _, .room held first, found⟩
  | sent place owned ran written _ ih =>
    cases pre with
    | nil => exact (plain.1 _ _ _ _ (Prod.mk.inj (List.cons.inj all).1).1).elim
    | cons _ _ =>
      obtain ⟨rfl, same⟩ := List.cons.inj all
      obtain ⟨mid, next, _, first, found⟩ := ih same
      exact ⟨mid, next, _, .sent place owned ran written first, found⟩
  | received place owned some_ held consumed _ ih =>
    cases pre with
    | nil => exact (plain.2 _ _ _ (Prod.mk.inj (List.cons.inj all).1).1).elim
    | cons _ _ =>
      obtain ⟨rfl, same⟩ := List.cons.inj all
      obtain ⟨mid, next, _, first, found⟩ := ih same
      exact ⟨mid, next, _, .received place owned some_ held consumed first, found⟩

/-- A settlement that was done is of a row of the table. -/
theorem TcpHostRan.settled_row (ran : TcpHostRan mem laws deviceMtu opens now host calls last)
    {log : List TcpLayerTopJoin.TcpSettleEv} {events : List LayerEvSettle} (live : Related host log events) {at_ : Usize}
    {sizes} (done : (.inr (.inl (at_, sizes)), .inr (.inl true)) ∈ calls) : ∃ row, SlotSome mem last at_ row := by
  obtain ⟨_, _, rfl⟩ := List.append_of_mem done
  obtain ⟨_, _, _, first, admitted, run, rest⟩ := ran.at_call
    ⟨fun _ _ _ _ is => (by cases is), fun _ _ _ is => (by cases is)⟩
  obtain ⟨_, there⟩ := first.related live
  obtain ⟨_, _, after⟩ := related_call there admitted run
  have counted := related_counted there
  have seats := (SeatsKept.of_call laws counted run).trans (rest.seats after)
  obtain ⟨⟨_, _⟩, settle, said⟩ := Library.bind_ok_inv run
  obtain ⟨is, rfl⟩ := Library.ok_pair_inj said
  cases Sum.inl.inj (Sum.inr.inj is)
  rcases TcpLayerTopJoin.settle_rows laws counted settle with ⟨no, _⟩ | ⟨-, -, _, read, -⟩
  · cases no
  · exact seats.row at_ _ (slotSome_of_read laws counted read)

/-- Calls that change who holds no row, and one more that gives no name and settles no place, leave the generations. -/
theorem TcpHostRan.keeps_generation {question : TcpSettleCall} {answer : TcpSettleAnswer}
    (plain : (∀ nm n u data, question ≠ .inl (.SendWritten nm n u, data)) ∧
      ∀ nm n data, question ≠ .inl (.ReceiveRead nm n, data)) {pre : List (TcpSettleCall × TcpSettleAnswer)}
    {log : List TcpLayerTopJoin.TcpSettleEv} {events : List LayerEvSettle} (live : Related host log events)
    (ran : TcpHostRan mem laws deviceMtu opens now host (pre ++ [(question, answer)]) last)
    (quiet : ∀ c ∈ pre, NumbersWithin (fun _ => False) c.1 c.2) (none_ : TcpLayerTopJoin.GivesNoNumber answer)
    {i : Usize} {row : fictionet_layer_tcp.conn.Conn B G} (slot : SlotSome mem last i row) :
    ∃ old, SlotSome mem host i old ∧ row.generation = old.generation := by
  obtain ⟨_, _, _, first, admitted, run, rest⟩ := ran.at_call plain
  obtain ⟨_, there⟩ := first.related live
  obtain ⟨_, _, after⟩ := related_call there admitted run
  obtain ⟨_, slot, late⟩ := rest.heldBut (but := fun _ => False) after (List.forall_mem_nil _) i row slot id
  obtain ⟨_, slot, same⟩ := TcpLayerTopJoin.call_keeps_generation laws (related_counted there) run none_ slot
  obtain ⟨old, slot, early⟩ := first.heldBut live quiet i _ slot id
  exact ⟨old, slot, late.generation.trans (same.trans early.generation)⟩

/-- The row an OPEN was answered for, after a list of calls that ends with calls that do not change who holds it. -/
theorem TcpHostRan.opened {who : fictionet_interface_streams.tcp.TcpName} {call} {data : Slice U8} {octets : List U8}
    (opening : TcpLayerTopJoin.opensCall call = true) {pre post : List (TcpSettleCall × TcpSettleAnswer)}
    {log : List TcpLayerTopJoin.TcpSettleEv} {events : List LayerEvSettle} (live : Related host log events)
    (ran : TcpHostRan mem laws deviceMtu opens now host
      (pre ++ (.inl (call, data), .inl (.Named who, octets)) :: post) last)
    (later : ∀ c ∈ post, NumbersWithin (· ≠ who.row) c.1 c.2) :
    ∀ row, SlotSome mem last who.row row → HeldFor (some who.generation) row := by
  obtain ⟨_, _, _, first, admitted, run, rest⟩ := ran.at_call
    ⟨fun _ _ _ _ same => (by cases same; cases opening), fun _ _ _ same => (by cases same; cases opening)⟩
  obtain ⟨_, there⟩ := first.related live
  obtain ⟨_, _, after⟩ := related_call there admitted run
  intro row slot
  obtain ⟨old, held, same⟩ := rest.heldBut after later who.row row slot fun ne => ne rfl
  obtain ⟨⟨_, _⟩, inner, run⟩ := Library.bind_ok_inv run
  obtain ⟨said, rfl⟩ := Library.ok_pair_inj run
  cases Sum.inl.inj said
  obtain ⟨number, numbered, owned⟩ := TcpLayerTopJoin.opened_number laws (related_counted there) inner opening held
  exact HeldFor.kept ⟨number, fun zero => numbered (Option.some.inj zero), owned⟩ same

end

variable {p : PublicProfile} {m : PublicModel p} {one two : p.TcpTable} {opens but : Usize → Prop}
  {calls : List (TcpSettleCall × TcpSettleAnswer)}

/-- The same of a call on a table TCP's theorem speaks of: the device MTU is no part of a row. -/
theorem TcpTableLive.heldBut_of (live : TcpTableLive p m one)
    (ran : TcpTableRanCalls p.tcp p.storage.tcpLayer m.base.mtu opens one calls two)
    (within : ∀ c ∈ calls, NumbersWithin but c.1 c.2) :
    RowsHeldBut p.tcp.fictionet_layer_tcpmemoryMemoryInst but one.host two.host := by
  obtain ⟨_, _, rel⟩ := live
  exact ran.1.heldBut rel within

theorem TcpTableLive.heldBut (live : TcpTableLive p m one)
    (ran : TcpTableRan p.tcp p.storage.tcpLayer m.base.mtu opens one two) :
    RowsHeldBut p.tcp.fictionet_layer_tcpmemoryMemoryInst opens one.host two.host := by
  obtain ⟨_, _, rel⟩ := live
  obtain ⟨⟨_, calls⟩, _⟩ := ran
  exact calls.heldBut rel calls.within

theorem TcpTableLive.seats (live : TcpTableLive p m one)
    (ran : TcpTableRan p.tcp p.storage.tcpLayer m.base.mtu opens one two) :
    SeatsKept p.tcp.fictionet_layer_tcpmemoryMemoryInst one.host two.host := by
  obtain ⟨_, _, rel⟩ := live
  obtain ⟨⟨_, calls⟩, _⟩ := ran
  exact ⟨(calls.seats rel).row, (calls.seats rel).count⟩

theorem TcpTableLive.listens (live : TcpTableLive p m one)
    (ran : TcpTableRan p.tcp p.storage.tcpLayer m.base.mtu opens one two)
    (empty : ListensEmpty p.tcp.fictionet_layer_tcpmemoryMemoryInst one.host) :
    ListensEmpty p.tcp.fictionet_layer_tcpmemoryMemoryInst two.host := by
  obtain ⟨_, _, rel⟩ := live
  obtain ⟨⟨_, calls⟩, _⟩ := ran
  exact calls.listens rel empty

theorem TcpTableLive.unopened (live : TcpTableLive p m one) :
    TcpLayerTopJoin.RowsUnopened p.tcp.fictionet_layer_tcpmemoryMemoryInst one.host := by
  obtain ⟨_, _, rel⟩ := live
  exact rel.unopened

/-- The row an OPEN was answered for is held for the name. -/
theorem TcpTableLive.opened (live : TcpTableLive p m one) {who : fictionet_interface_streams.tcp.TcpName} {call}
    {data : Slice U8} {octets : List U8} {pre post : List (TcpSettleCall × TcpSettleAnswer)}
    (opening : TcpLayerTopJoin.opensCall call = true)
    (ran : TcpTableRanCalls p.tcp p.storage.tcpLayer m.base.mtu opens one
      (pre ++ (.inl (call, data), .inl (.Named who, octets)) :: post) two)
    (later : ∀ c ∈ post, NumbersWithin (· ≠ who.row) c.1 c.2) :
    ∀ row, SlotSome p.tcp.fictionet_layer_tcpmemoryMemoryInst two.host who.row row →
      HeldFor (some who.generation) row := by
  obtain ⟨_, _, rel⟩ := live
  have held := ran.1.opened opening rel later
  exact held

end StackGlue.Poll
