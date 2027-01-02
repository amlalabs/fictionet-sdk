import StackProofs.Lemmas.TcpSettleAsked
import TcpLayer.Top.Calls.MemoryFitted
import TcpLayer.Top.Calls.SettleKept
import TcpLayer.Top.Calls.SettledPlaces
import TcpLayer.Top.Join.SeatsKept
import TcpLayer.Top.Join.SettledTwice
import TcpLayer.Top.Wake.Rests

/-! # What a settlement of the table does to the rows of TCP -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpLayerTopInv (SlotSome TcpStorageLaws)
open TcpLayerTopJoin
open TcpProtoSpec.HostCalls (rowPlaces)
open StackEffect.StorageSliceVec (TcpMemoryLaws)

set_option autoImplicit false

namespace StackEffect

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}
  {host next : fictionet_layer_tcp.Tcp TM B G C O} {at_ : Usize} {did : Bool} {opens : Usize → Prop}

local notation "Mem" => tcp.fictionet_layer_tcpmemoryMemoryInst

variable (laws : TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst) (memory : TcpMemoryLaws tcp)
include laws memory

section
variable (back : TcpGaveBack tcp host at_ next)
include back

theorem TcpGaveBack.numbers : NumbersKept Mem opens host next :=
  back.keep memory (fun held _ run => held.trans (settle_numbers laws run).1) (HoldersKept.refl _).numbers

/-- Every other row is held as it was. -/
theorem TcpGaveBack.heldBut : RowsHeldBut Mem (· = at_) host next :=
  back.keep memory (fun held _ run => held.trans fun i row slot other => (settle_held laws run).1 i row slot fun is => other is.2)
    (HoldersKept.refl _).heldBut

end

variable (settled : TcpSettled tcp host at_ did next)
include settled

theorem TcpSettled.numbers : NumbersKept Mem opens host next :=
  settled.keep memory (fun held _ run => held.trans (settle_numbers laws run).1) (HoldersKept.refl _).numbers

theorem TcpSettled.seats : SeatsKept Mem host next :=
  settled.keep memory (fun held _ run => held.trans (settle_seats laws run)) (HoldersKept.refl _).seats

/-- Every row is held as it was, but the one that is made free. -/
theorem TcpSettled.heldBut : RowsHeldBut Mem (fun i => did = true ∧ i = at_) host next := by
  obtain ⟨back, settle⟩ := settled
  obtain ⟨rfl, -⟩ | ⟨-, _, _, -, first⟩ := back.asked memory
  · exact (settle_held (memoryOf := fun _ => none) (sizes := none) laws settle).1
  · exact settled_twice_held laws first settle

omit memory settled in
private theorem bare_of_answer (answer : fictionet_layer_tcp.Tcp.has_memory Mem host at_ = ok false) :
    ¬ (rowPlaces Mem host.rows at_.val).HasMemory := fun has => by
  obtain ⟨_, again, iff⟩ := TcpTop.has_memory_answers laws host at_
  cases Library.ok_inj (answer.symm.trans again)
  exact nomatch iff.mpr has

omit settled in
/-- Where a row takes its memory at an open, one that gave it back has none once the program let it go in TIME-WAIT. -/
theorem TcpGaveBack.rests_bare (back : TcpGaveBack tcp host at_ next) (gives : tcp.AT_OPEN = ok true)
    (counted : ∃ n, (Mem).fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count next.rows = ok n)
    (rests : PlaceRests Mem next at_) : ¬ (rowPlaces Mem next.rows at_.val).HasMemory := by
  obtain ⟨rfl, asked⟩ | ⟨-, _, _, sized, run⟩ := back.asked memory
  · exact bare_of_answer laws (asked gives)
  · exact TcpTop.settle_rests_bare laws ((TcpTop.settle_others laws run).count ▸ counted) sized noPlaces_fit noPlaces_bare
      run rests

omit settled in
/-- Nor has one that a settlement keeps. -/
theorem TcpSettled.rests_bare (settled : TcpSettled tcp host at_ false next) (gives : tcp.AT_OPEN = ok true)
    (counted : ∃ n, (Mem).fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count next.rows = ok n)
    (rests : PlaceRests Mem next at_) : ¬ (rowPlaces Mem next.rows at_.val).HasMemory := by
  obtain ⟨back, settle⟩ := settled
  cases TcpTop.settle_same settle
  exact back.rests_bare laws memory gives counted rests

omit memory in
/-- The row that is made free has no number. -/
theorem TcpSettled.zero (freed : did = true) {row} (slot : SlotSome Mem next at_ row) : row.generation = 0#u64 := by
  obtain ⟨_, settle⟩ := settled
  exact (settle_numbers (memoryOf := fun _ => none) (sizes := none) (opens := fun _ => False) laws settle).2 freed rfl row slot

omit memory settled in
/-- A row that is not made free, and that stands where TCP has no report, has something left. -/
theorem TcpSettled.left {config : TcpProtoSpec.HostCalls.TcpHostConfig} {key : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {mtu : U32} {log : List TcpSettleEv} {events : List LayerEvSettle}
    {later there last : fictionet_layer_tcp.Tcp TM B G C O} {now : U64} {row : fictionet_layer_tcp.conn.Conn B G}
    (settled : TcpSettled tcp host at_ false next) (slot : SlotSome Mem next at_ row)
    (rel : TcpTop.TcpRel Mem laws config key cookieKey mtu there log events)
    (set : fictionet_layer_tcp.Tcp.set_device_mtu Mem later mtu = ok there)
    (none_ : TcpTop.pull Mem later now = ok (.Nothing, last)) (held : SlotSome Mem later at_ row) :
    ¬ TcpTop.RowOver row := by
  obtain ⟨_, settle⟩ := settled
  obtain rfl := TcpTop.settle_same settle
  exact TcpTop.settle_kept_left (memoryOf := fun _ => none) (sizes := none) rel set none_ held settle trivial trivial slot

/-- Where a row takes its memory at an open, the row that is made free has none, and no row gets any. -/
theorem TcpSettled.bare (gives : tcp.AT_OPEN = ok true) {i : Usize}
    (counted : ∃ n, (Mem).fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count host.rows = ok n)
    (was : did = true ∧ i = at_ ∨ ¬ (rowPlaces Mem host.rows i.val).HasMemory) :
    ¬ (rowPlaces Mem next.rows i.val).HasMemory := by
  obtain ⟨back, settle⟩ := settled
  obtain ⟨rfl, asked⟩ | ⟨-, _, first, sized, run⟩ := back.asked memory
  · refine TcpTop.settle_bare laws settle counted (was.elim ?_ id)
    rintro ⟨-, rfl⟩
    exact bare_of_answer laws (asked gives)
  · refine TcpTop.settle_bare laws settle ((TcpTop.settle_others laws run).count ▸ counted)
      (TcpTop.settle_empties laws counted sized noPlaces_bare run (was.imp_left fun ⟨freed, own⟩ => ⟨?_, own⟩))
    rcases settle_rows laws counted run with ⟨rfl, rfl, busy⟩ | ⟨yes, -⟩ | ⟨yes, -⟩
    · rcases settle_rows (memoryOf := fun _ => none) (sizes := none) laws counted settle with ⟨rfl, -⟩ | ⟨-, -, over⟩ | ⟨-, no, -⟩
      · cases freed
      · exact (busy sized noPlaces_fit over).elim
      · cases no
    all_goals exact yes

end StackEffect
