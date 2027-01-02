import TcpLayer.Top.Join.ListenEmptySteps
import TcpLayer.Top.Join.NumbersKept
import TcpLayer.Top.Join.SeatsKept
import TcpLayer.Top.Ran.Holders
import TcpLayer.Top.Calls.IoAnswersCore
import TcpLayer.Top.Wake.TextTimed

/-! # The calls of a run change who holds no row but those they open, release or settle

`CallsRan.heldBut` reads it off the calls and their answers, so a refused OPEN or RELEASE changes nothing.
`CallsRan.numbers`: calls that give no name number no row. `CallsRan.held`: the row of a place that such a call does not
touch, after the run. `CallsRan.opened` is the other half: the program holds the connection that an OPEN was answered for
after the run, where no later call changes who holds its row. `CallsRan.seats`: no call takes a row out of its place, and
`CallsRan.settled_row`: only a row that is there is settled. `CallsRan.listens`: none queues something to send on a row in
LISTEN. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopJoin TcpProtoSpec.HostCalls
open TcpRan (RowStep)
open fictionet_interface_streams.tcp (TcpName TcpHostCall)

set_option autoImplicit false

namespace TcpTop

local notation "Ran" => List (TcpSettleCall × TcpSettleAnswer)

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem} {config : TcpHostConfig}
  {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32} {opens but : Usize → Prop} {now : U64}
  {host last : Tcp M Bf Rn Rw Ow} {calls : Ran} {log : List TcpSettleEv} {events : List LayerEvSettle}

/-- Each call of the run asks for rows of `opens` alone. -/
theorem CallsRan.within (ran : CallsRan mem deviceMtu opens now host calls last) :
    ∀ c ∈ calls, NumbersWithin opens c.1 c.2 := by
  induction ran with
  | nil => exact List.forall_mem_nil _
  | call _ within _ _ ih => exact List.forall_mem_cons.mpr ⟨within.numbers _, ih⟩
  | unsent _ _ _ ih | unread _ _ _ ih | room _ _ _ ih | lent _ _ _ ih => exact ih
  | sent _ _ _ _ _ ih | received _ _ _ _ _ ih | closed _ _ _ ih | aborted _ _ _ ih =>
    exact List.forall_mem_cons.mpr ⟨OpensWithin.numbers (by exact nofun) _, ih⟩

theorem CallsRan.heldBut (ran : CallsRan mem deviceMtu opens now host calls last)
    (live : TcpRel mem laws config key cookieKey deviceMtu host log events)
    (within : ∀ c ∈ calls, NumbersWithin but c.1 c.2) : RowsHeldBut mem but host last :=
  ran.each (R := RowsHeldBut mem but) live .trans (fun kept _ => kept.heldBut) fun here live run =>
    .of_call laws (rows_counted live) run (within _ here)

theorem CallsRan.seats (ran : CallsRan mem deviceMtu opens now host calls last)
    (live : TcpRel mem laws config key cookieKey deviceMtu host log events) : SeatsKept mem host last :=
  ran.each (R := SeatsKept mem) live .trans (fun kept _ => kept.seats) fun _ live run => .of_call laws (rows_counted live) run

theorem CallsRan.listens (ran : CallsRan mem deviceMtu opens now host calls last)
    (live : TcpRel mem laws config key cookieKey deviceMtu host log events) (empty : ListensEmpty mem host) :
    ListensEmpty mem last :=
  ran.each (R := fun a b => ListensEmpty mem a → ListensEmpty mem b) live (fun first then_ empty => then_ (first empty))
    (fun kept _ empty => empty.of_holders kept) (fun _ live run empty => empty.of_step laws (rows_counted live) run) empty

/-- Calls that give no name leave each row with the generation it had, or cleared. -/
theorem CallsRan.numbers (ran : CallsRan mem deviceMtu opens now host calls last)
    (live : TcpRel mem laws config key cookieKey deviceMtu host log events)
    (unnamed : ∀ c ∈ calls, ∀ who octets, c.2 ≠ .inl (.Named who, octets)) : TcpLayerTopJoin.NumbersKept mem but host last :=
  ran.each (R := TcpLayerTopJoin.NumbersKept mem but) live .trans (fun kept _ => kept.numbers) fun here live run =>
    call_numbers laws (rows_counted live) run (unnamed _ here)

/-- The row of a place where no call changes who holds it, after the run. -/
theorem CallsRan.held (ran : CallsRan mem deviceMtu opens now host calls last)
    (live : TcpRel mem laws config key cookieKey deviceMtu host log events) {place : Usize}
    (within : ∀ c ∈ calls, NumbersWithin (· ≠ place) c.1 c.2) {old : conn.Conn Bf Rn}
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row host.rows place = ok (some old)) :
    ∃ row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row last.rows place = ok (some row) ∧ HeldAs old row := by
  have prior := slotSome_of_read laws (rows_counted live) read
  obtain ⟨row, slot⟩ := (ran.seats live).row place old prior
  obtain ⟨was, there, held⟩ := ran.heldBut live within place row slot fun ne => ne rfl
  obtain rfl := SlotSome.unique there prior
  exact ⟨row, slot.choose_spec.2.2, held⟩

/-- A settlement that was done is of a row of the table. -/
theorem CallsRan.settled_row (ran : CallsRan mem deviceMtu opens now host calls last)
    (live : TcpRel mem laws config key cookieKey deviceMtu host log events) {at_ : Usize} {sizes}
    (done : (.inr (.inl (at_, sizes)), .inr (.inl true)) ∈ calls) : ∃ row, SlotSome mem last at_ row := by
  obtain ⟨_, _, rfl⟩ := List.append_of_mem done
  obtain ⟨_, _, _, _, _, there, step, onward, rest⟩ := ran.split live
  cases step with
  | call _ _ run =>
  have counted := rows_counted there
  have seats := (SeatsKept.of_call laws counted run).trans (rest.seats onward.after)
  obtain ⟨⟨_, _⟩, settle, said⟩ := Library.bind_ok_inv run
  obtain ⟨is, rfl⟩ := Library.ok_pair_inj said
  cases Sum.inl.inj (Sum.inr.inj is)
  rcases settle_rows laws counted settle with ⟨no, _⟩ | ⟨-, -, _, read, -⟩ | ⟨-, -, ⟨_, read, -⟩, -⟩
  · cases no
  all_goals exact seats.row at_ _ (slotSome_of_read laws counted read)

/-- After an OPEN that was answered with a name, and calls that do not change who holds its row, the program holds the
connection. -/
theorem CallsRan.opened {who : TcpName} {call : TcpHostCall} {data : Slice U8} {octets : List U8}
    (opening : opensCall call = true) {pre post : Ran}
    (live : TcpRel mem laws config key cookieKey deviceMtu host log events)
    (ran : CallsRan mem deviceMtu opens now host (pre ++ (.inl (call, data), .inl (.Named who, octets)) :: post) last)
    (later : ∀ c ∈ post, NumbersWithin (· ≠ who.row) c.1 c.2) : RowOwnsName mem last who := by
  obtain ⟨_, _, _, _, _, there, step, onward, rest⟩ := ran.split live
  cases step with
  | call _ _ run =>
  obtain ⟨⟨_, _⟩, inner, run⟩ := Library.bind_ok_inv run
  obtain ⟨said, rfl⟩ := Library.ok_pair_inj run
  cases Sum.inl.inj said
  obtain ⟨_, slot, number, numbered, owned⟩ := opened_number laws (rows_counted there) inner opening
  obtain ⟨_, read, same⟩ := rest.held onward.after later slot.choose_spec.2.2
  exact ⟨numbered, _, read, same.generation.trans number, same.orphaned.trans owned⟩

end TcpTop
