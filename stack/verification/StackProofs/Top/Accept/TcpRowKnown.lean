import StackProofs.Top.Accept.NamedLookup
import StackProofs.Top.Accept.SizesHeld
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
    (sizes : SizesHeld s before)
    {at_ : Usize} {row : fictionet_layer_tcp.conn.Conn p.B p.G}
    (slot : SlotSome p.tcp.fictionet_layer_tcpmemoryMemoryInst before.sockets.tcp.host at_ row)
    (opened : row.generation ≠ 0#u64) : g.leaving ≠ [] ∨ ∃ h, g.nm h = some ⟨at_, row.generation⟩ := by
  obtain ⟨es, read, -⟩ := table.ready.entries.read
  obtain ⟨e, there⟩ : ∃ e, es[at_]? = some e := by
    by_contra none_
    exact opened (table.free es read at_ row (fun e there => (none_ ⟨e, there⟩).elim) slot)
  have inside : at_.val < es.length := (List.getElem?_eq_some_iff.mp there).1
  have named := sizes.tcpNamed
  rw [← sizes.tcpEntries es read] at named
  obtain ⟨place, is⟩ : ∃ place : U32, place.val = at_.val := ⟨U32.ofNatCore at_.val (by scalar_tac), by simp⟩
  obtain rfl : UScalar.cast .Usize place = at_ := UScalar.eq_of_val_eq ((handleRow_val place).trans is)
  have here : es.val[place.val]? = some e := by rw [← handleRow_val place]; exact there
  cases state : e.state with
  | Free => exact (opened (table.free.entry read there state slot)).elim
  | Leaving =>
    obtain ⟨x, left, -⟩ := (program.leaving place e ⟨es, read, here⟩).mp state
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
