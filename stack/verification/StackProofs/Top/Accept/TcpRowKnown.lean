import StackProofs.Effect.Sockets.TcpRows
import StackProofs.Top.Accept.NamedLookup
import StackProofs.Top.Glue.PollReturnsTcpTable

/-! # A TCP row with a connection is one the program knows of

A row whose generation is not 0 is of a socket the program has, with that connection, or of one it left.

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpLayerTopInv (SlotSome)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {o : Offsets} {s : Settings} {g : Program} {r : Records}

theorem ProgramOf.row_known (program : ProgramOf o s before g r) (table : PublicTcpTableKept p before.sockets.tcp)
    {at_ : Usize} {row : fictionet_layer_tcp.conn.Conn p.B p.G}
    (slot : SlotSome p.tcp.fictionet_layer_tcpmemoryMemoryInst before.sockets.tcp.host at_ row)
    (opened : row.generation ≠ 0#u64) : g.leaving ≠ [] ∨ ∃ h, g.nm h = some ⟨at_, row.generation⟩ := by
  obtain ⟨⟨places, counted, all⟩, ⟨es, read, length⟩, small⟩ := program.tcpPlaces
  obtain ⟨count, counted', inside, -⟩ := id slot
  rw [StackEffect.tcpSockets_rows_eq] at counted
  obtain rfl := Library.ok_inj (counted.symm.trans counted')
  obtain ⟨place, is⟩ : ∃ place : U32, place.val = at_.val := ⟨U32.ofNatCore at_.val (by scalar_tac), by simp⟩
  obtain rfl : UScalar.cast .Usize place = at_ := UScalar.eq_of_val_eq ((handleRow_val place).trans is)
  obtain ⟨e, here⟩ : ∃ e, es.val[place.val]? = some e :=
    ⟨_, List.getElem?_eq_getElem (by change _ < es.length; omega)⟩
  have there : es[(UScalar.cast .Usize place : Usize)]? = some e := by rw [← handleRow_val place] at here; exact here
  cases state : e.state with
  | Free => exact (opened (table.free es read _ e row there state slot)).elim
  | Leaving =>
    obtain ⟨x, left, -⟩ := program.leaving place e ⟨es, read, here⟩ state
    exact .inl (List.ne_nil_of_mem left)
  | Named =>
    have number := (table.named es read _ e row there state slot).generation
    have named := program.tcp { row := place, tag := e.tag } e
      ⟨table.tagged.tagged es read place.val e here state, ⟨es, read, here⟩, rfl⟩
    refine .inr ⟨_, named.nm.trans ?_⟩
    cases kept : e.opened with
    | none => rw [kept] at number; exact (opened number).elim
    | some _ => rw [kept] at number; rw [number]; rfl

#print axioms ProgramOf.row_known

end StackAccept
