import StackProofs.Top.Glue.PollTcpTableLiveHolders
import TcpLayer.Top.Calls.RanHolders
import StackProofs.Top.Glue.PollTcpNewEntry
import StackProofs.Top.Glue.PollTcpTableGrown
import StackProofs.Top.Glue.PollTcpTableRanAdd

/-! # The rows of the entries keep their generations when a socket is added

`add_tcp` makes no entry free, gives memory to a free row alone, and takes an entry whose row has generation 0. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Storage
open StackEffect (TcpRowGiven)
open StackEffect.StorageSliceVec (TcpMemoryLaws)
open TcpLayerTopJoin (HoldersKept NumbersKept RowsKept)

set_option autoImplicit false

namespace StackGlue.Poll

section

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O} {larger fitted : sockets.tcp.TcpSockets TM TE B G C O}
  {found : Option Usize} {opens : Usize → Prop}

local notation "Mem" => tcp.fictionet_layer_tcpmemoryMemoryInst

/-- A row that is given memory has generation 0, and the others have the one they had. -/
theorem _root_.StackEffect.TcpRowGiven.numbers {buffers} (given : TcpRowGiven tcp larger buffers found fitted)
    (laws : TcpLayerTopInv.TcpStorageLaws Mem) (memory : TcpMemoryLaws tcp) :
    NumbersKept Mem opens larger.host fitted.host := by
  cases given with
  | kept | full => exact (HoldersKept.refl _).numbers
  | @fitted at_ places _ _ _ _ _ fit =>
    obtain ⟨_, rows', brought, same, -⟩ := memory.rowMemory larger.host.rows places
    have rows : NumbersKept Mem opens larger.host { larger.host with rows := rows' } :=
      (RowsKept.of_reads same.count fun i => .inl (same.row i)).holders.numbers
    cases fit with
    | refused refused => cases Library.ok_inj (brought.symm.trans refused); exact rows
    | @fits new _ _ _ came refit =>
      cases Library.ok_inj (brought.symm.trans came)
      exact rows.trans (TcpLayerTopJoin.settle_numbers laws (memoryOf := fun _ => some new)
        (sizes := some (StackEffect.StorageSliceVec.memoryPlaces places)) refit).1

end

variable {p : PublicProfile} {m : PublicModel p} {ss after : p.Sockets}

theorem TcpTableLive.numbered_add_tcp (live : TcpTableLive p m ss.tcp) (numbered : TcpRowsNumbered p.tcp ss.tcp)
    {answer} {buffers} (run : sockets.SocketSet.add_tcp p.tcp p.udp ss buffers = ok (answer, after)) :
    TcpRowsNumbered p.tcp after.tcp := by
  have laws := p.storage.tcpLayer
  have memory := p.storage.tcpMemory
  have entriesLaw := p.storage.tcpEntries
  obtain ⟨more, larger, found, fitted, grown, given, is, wrote⟩ :=
    public_tcp_add_entries laws memory entriesLaw numbered.seated.sized run
  have live := live.grown grown
  have numbered := numbered.grown laws entriesLaw grown
  obtain ⟨calls, ran⟩ := TcpRowGiven.calls (mtu := m.base.mtu) memory given
  have free := numbered.free.keep entriesLaw (opens := fun _ => False) (given.numbers laws memory)
    (.of_entries given.entries) fun _ no => no.elim
  have named := numbered.named.step (live.heldBut ran.ran) (fun es read => TcpOpenedKept.refl larger es (given.entries ▸ read))
    fun es read i e row isFree here inUse _ => by
      obtain ⟨_, again, whether⟩ := StackEffect.tcpSockets_free_iff (at_ := i) (given.entries ▸ read)
      obtain ⟨_, there, state, -⟩ := whether.mp (Library.ok_inj (again.symm.trans isFree))
      cases here.symm.trans there
      cases state.symm.trans inUse
  have host : after.tcp.host = fitted.host := congrArg (·.host) is
  obtain ⟨es, _, read, -⟩ := entriesLaw fitted.entries
  obtain ⟨final, left, length, same⟩ := wrote es read
  have was {i : Usize} {e' : sockets.TcpEntry} (here : final[i]? = some e') : ∃ e, es[i]? = some e ∧ KeptOrNew e e' := by
    have inside := Nat.lt_of_lt_of_eq (List.getElem?_eq_some_iff.mp here).1 length
    have there : es[i]? = some (es.val[i.val]'inside) := (slice_getElem?_eq_val _ _).trans (List.getElem?_eq_getElem _)
    exact ⟨_, there, same i _ e' there here⟩
  refine ⟨fun _ again i row unused slot => ?_, fun _ again i e' row here inUse slot => ?_, ?_, ?_⟩
  · cases Library.ok_inj (again.symm.trans left)
    rw [host] at slot
    refine free es read i row (fun e here => ?_) slot
    have inside := Nat.lt_of_lt_of_eq (List.getElem?_eq_some_iff.mp here).1 length.symm
    have there : final[i]? = some (final.val[i.val]'inside) :=
      (slice_getElem?_eq_val _ _).trans (List.getElem?_eq_getElem _)
    exact (same i e _ here there).elim (fun is => is ▸ unused _ there) (·.1)
  · cases Library.ok_inj (again.symm.trans left)
    rw [host] at slot
    obtain ⟨e, there, rfl | ⟨isFree, _, _, -, rfl⟩⟩ := was here
    · exact named es read i _ row there inUse slot
    · have zero := free.entry read there isFree slot
      rw [StackEffect.newTcpEntry_opened]
      exact ⟨zero, nofun, ((live.ran ran.ran).unopened i row slot zero).owned⟩
  · exact (numbered.seated.step (live.seats ran.ran) (.of_entries given.entries)).step
      (host ▸ (HoldersKept.refl _).seats) fun _ again => ⟨final, left, by
        cases Library.ok_inj (again.symm.trans read); exact length⟩
  · rw [host]
    exact live.listens ran.ran numbered.listens

end StackGlue.Poll
