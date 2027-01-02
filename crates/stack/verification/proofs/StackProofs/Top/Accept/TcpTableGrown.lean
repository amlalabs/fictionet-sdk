import StackProofs.Top.Accept.TcpTableFrom
import StackProofs.Top.Accept.TcpRowWritten

/-! # The ledger is true of a table that grew

The entry that came is empty, so no handle names it. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackEffect (TcpTableGrown)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {o : Offsets} {s : Settings} {g : Program} {r : Records} {set : p.Sockets}
  {larger : p.TcpTable} {more : Bool}

/-- `given`: the program was given handles of rows of the table alone. -/
theorem TcpTableOf.grown (table : TcpTableOf o s set g r) (from_ : TcpTableFrom p s r set.tcp)
    (numbered : TcpRowsNumbered p.tcp set.tcp)
    (given : ∀ es, p.tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref set.tcp.entries = ok es →
      ∀ row ∈ g.tcpRows, row.val < es.length)
    (grown : TcpTableGrown p.tcp set.tcp larger more) : TcpTableOf o s { set with tcp := larger } g r := by
  obtain ⟨es, _, read, -⟩ := p.storage.tcpEntries set.tcp.entries
  obtain ⟨now, readNow, is⟩ := grown.storage.entries _ read
  obtain ⟨_, _, rel⟩ := from_
  have epoch : larger.epoch = set.tcp.epoch := congrArg (·.epoch) grown.fields
  have forth {row e} : TcpEntryAt set row e → TcpEntryAt { set with tcp := larger } row e := by
    rintro ⟨_, again, here⟩
    cases Library.ok_inj (read.symm.trans again)
    exact ⟨now, readNow, by rw [is, List.getElem?_append_left (List.getElem?_eq_some_iff.mp here).1, here]⟩
  have back {row e} : TcpEntryAt { set with tcp := larger } row e →
      TcpEntryAt set row e ∨ es.length ≤ row.val ∧ e = .EMPTY := by
    rintro ⟨_, again, here⟩
    cases Library.ok_inj (readNow.symm.trans again)
    rw [is, List.getElem?_append] at here
    split at here
    · exact .inl ⟨es, read, here⟩
    · next past => exact .inr ⟨Nat.not_lt.mp past, List.eq_of_mem_replicate (List.mem_of_getElem? here)⟩
  have named {k e} : TcpNamed { set with tcp := larger } k e ↔ TcpNamed set k e := by
    refine ⟨fun ⟨minted, at_, tag⟩ => ⟨minted, (back at_).resolve_right ?_, tag⟩, fun ⟨minted, at_, tag⟩ => ⟨minted, forth at_, tag⟩⟩
    rintro ⟨-, rfl⟩
    rw [sockets.TcpEntry.EMPTY] at tag
    exact minted tag.symm
  exact { table with
    tcps := fun k => (table.tcps k).trans (exists_congr fun _ => named.symm)
    tcp := fun k e has =>
      have was := table.tcp k e (named.1 has)
      { was with room := by rw [epoch]; exact was.room, dated := by rw [epoch]; exact was.dated }
    leaving := fun row e at_ left => by
      rcases back at_ with was | ⟨-, rfl⟩
      · obtain ⟨x, mem, rfl, on, had⟩ := table.leaving row e was left
        refine ⟨x, mem, rfl, on, fun now slot => ?_⟩
        obtain ⟨_, _, here⟩ := was
        obtain ⟨old, prior⟩ := numbered.seated.row _ ‹_› (UScalar.cast .Usize x.1) e
          ((slice_getElem?_eq_val _ _).trans (by rw [handleRow_val]; exact here))
        rw [on] at slot
        have counted := TcpTop.rows_counted rel
        obtain ⟨_, -, longer, -⟩ := grown.storage.rows
        rw [grown.host] at slot
        cases TcpLayerTopJoin.SlotSome.unique slot
          ((TcpLayerTopJoin.grown_slots p.storage.tcpLayer counted longer).1 _ old prior)
        exact had _ (on ▸ prior)
      · rw [sockets.TcpEntry.EMPTY] at left
        cases left
    tcpRows := fun row e at_ => by
      rcases back at_ with was | ⟨past, rfl⟩
      · exact table.tcpRows row e was
      · rw [List.count_eq_zero.mpr fun mem => absurd (given es read row mem) past.not_gt, sockets.TcpEntry.EMPTY]
        rfl
    ahead := fun k e nm has is => by
      have ahead := table.ahead k e nm (named.1 has) is
      exact ahead.after List.prefix_rfl (fun _ _ holds row slot same =>
        holds row (grown.named_row rel (TcpLayerTopJoin.named_append ahead.named) slot same) same) le_rfl }

end StackAccept
