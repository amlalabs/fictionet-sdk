import StackProofs.Top.Accept.MemoryFrom
import StackProofs.Top.Accept.NewTcpSocket
import StackProofs.Top.Accept.TcpRunsKept

/-! # The call told the program of the memory of its TCP sockets

New memory of a place on record is for the new socket of the call, or for a place that no socket of the program is on
(`TellsOne.tellsMemory`).

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackEffect.StorageSliceVec (memoryPlaces)
open StackGlue.Poll

set_option autoImplicit false

namespace StackAccept

variable {p : PublicProfile} {o : Offsets} {s : Settings} {before after : p.State} {call : PublicCall p before after}
  {m next : PublicModel p} {seen : List (PublicObservation p)} {g told : Program} {r more : Records} {step : Step}
  {items : List UdpItem}

/-- New memory of a place on record is for the new socket of the call, with the size it asks for, or the place got none and no
socket of the program is on it: the call gave its socket up, or TCP handed up in it that the last connection there ended. -/
def MemoryTold (s : Settings) (log : List TcpLayerTopJoin.TcpSettleEv) (told : Program) (call : ProgramCall) : Prop :=
  ∀ e ∈ log, ∀ slot memory, e.fitted slot = some memory → s.tcpAtOpen = true ∧
    (¬ memory.HasMemory ∧ (∀ h ∈ told.tcps, h.row.val ≠ slot) ∧ (call.goneTcp = none → setsTcpClock call = true) ∨
      (∃ h, call.newTcp = some h ∧ h.row.val = slot) ∧ ∃ buffers places,
        tcpBuffersAsked call = some buffers ∧ sockets.layout.TcpPlaces.at_open buffers = ok places ∧ memory = memoryPlaces places)

theorem TellsOne.memory_told (tells : TellsOne o s r (recordsSeen seen items) g told step)
    (said : step.call = shownBy call) (atOpen : p.tcp.AT_OPEN = ok s.tcpAtOpen)
    {r' : Records} (table : TcpTableOf o s before.sockets g r')
    (saw : call.Saw m next seen) (reached : PublicReached p before m) (follows : m.Follows seen next)
    (there : PublicReached p after next) (sized : StackEffect.TcpTableSized p.tcp before.sockets.tcp)
    (seated : TcpSeated p.tcp after.sockets.tcp) : MemoryTold s (recordsSeen seen items).tcpLog told step.call := by
  intro e member slot memory fitted
  obtain ⟨gives, from_⟩ := saw.memory_from reached follows there sized seated member fitted
  refine ⟨Library.ok_inj (atOpen.symm.trans gives), ?_⟩
  cases from_ with
  | fresh made row wanted asked is => rw [said]; exact .inr ⟨⟨_, made, row⟩, _, _, wanted, asked, is⟩
  | gone left row none_ =>
    obtain ⟨had, rest⟩ := tells.gone_tcp (said ▸ left)
    refine .inl ⟨none_, fun k has same => ?_, fun stays => nomatch (said ▸ left).symm.trans stays⟩
    obtain ⟨old, ne⟩ := rest k has
    exact table.rows_apart had old ne (UScalar.eq_of_val_eq (same.trans row.symm))
  | left up read here leaving none_ =>
    obtain rfl : told = g := tells.2.2 (by rw [said]; cases call <;> first | rfl | cases up)
    refine .inl ⟨none_, fun k has same => ?_, fun _ => by rw [said]; cases call <;> exact up⟩
    obtain ⟨e', named⟩ := (table.tcps k).mp has
    obtain ⟨-, ⟨_, again, there⟩, -⟩ := id named
    cases Library.ok_inj (read.symm.trans again)
    rw [same] at there
    cases Option.some.inj (here.symm.trans there)
    cases leaving.symm.trans (table.tcp k _ named).named

theorem TellsOne.tellsMemory (tells : TellsOne o s r more g told step) {log : List TcpLayerTopJoin.TcpSettleEv}
    (memory : MemoryTold s log told step.call) : TellsMemory s log g told step.call :=
  fun e member slot memory' fitted => (memory e member slot memory' fitted).imp_right (Or.imp (And.imp_right And.left) (And.imp_left
    fun ⟨_, made, row⟩ => ⟨_, tells.1.new_row made, _, List.mem_singleton_self _, row⟩))

end StackAccept
