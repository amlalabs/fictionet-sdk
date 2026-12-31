import StackProofs.Acceptance.WholeStack
import StackProofs.Top.Accept.TcpPlacesNow
import StackProofs.Top.Glue.PollNetStartMemory

/-! # The places for TCP sockets where each keeps the memory it comes with

On such storage no call gives a place other memory (`Replay.none_fitted`). So after every sequence of calls each place has
the memory that the constructor got it (`MadeAsAsked.placeMemory`), and a socket that finds a place there has
memory (`MadeAsAsked.socket_memory`). `add_tcp` then has two reasons to answer that there is no place
(`MadeAsAsked.no_place`): every place that is free has smaller buffers than were asked for, or no socket can have such
buffers. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpProtoSpec.HostCalls (rowPlaces)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {state : p.State} {o : Offsets} {s : Settings} {start : PublicNetStart p state} {r : Records}

theorem TellsMemory.none_fitted {log : List TcpLayerTopJoin.TcpSettleEv} {g told : Program} {call : ProgramCall}
    (tells : TellsMemory s log g told call) (fixed : s.tcpAtOpen = false) : ∀ e ∈ log, ∀ slot, e.fitted slot = none :=
  fun e member _ => Option.eq_none_iff_forall_ne_some.mpr fun _ gives => nomatch fixed.symm.trans (tells e member _ _ gives).1

theorem Replay.none_fitted {steps : List Step} {g : Program} (replay : Replay o s steps g r) (fixed : s.tcpAtOpen = false) :
    ∀ e ∈ r.tcpLog, ∀ slot, e.fitted slot = none := by
  induction replay with
  | nil => exact List.forall_mem_nil _
  | next _ _ _ _ _ _ _ tells _ ih => exact List.forall_mem_append.mpr ⟨ih, tells.2.1.none_fitted fixed⟩

variable (made : MadeAsAsked o start s) (fixed : p.tcp.AT_OPEN = ok false)
include made

include fixed in
theorem MadeAsAsked.keeps_memory : s.tcpAtOpen = false := Library.ok_inj (made.tcpAtOpen.symm.trans fixed)

variable (quiet : ∀ e ∈ r.tcpLog, ∀ slot, e.fitted slot = none)
include quiet

theorem MadeAsAsked.placeMemory (row : U32) :
    placeMemory s r row = rowPlaces p.tcp.fictionet_layer_tcpmemoryMemoryInst start.tcpArenas.rows row.val := by
  rw [StackAccept.placeMemory, Settings.after, ← List.nil_append r.tcpLog, TcpLayerTopJoin.after_append_quiet _ quiet, made.tcp]
  simp [TcpProtoSpec.HostCalls.tcpHostConfig, TcpProtoSpec.HostCalls.nameRow]

include fixed

/-- What a socket that finds a place gets there is memory. -/
theorem MadeAsAsked.socket_memory {row : U32} {buffers : sockets.layout.TcpBuffers} {memory : TcpProtoSpec.HostCalls.RowPlaces} (inside : row.val < tcpPlacesNow s r)
    (has : TcpMemoryAt s r row buffers memory) : memory.HasMemory := by
  rw [TcpMemoryAt, made.keeps_memory fixed] at has
  obtain ⟨rfl, -⟩ := has
  obtain ⟨n, counted, places, -⟩ := made.tcpPlaces
  have few : tcpPlacesNow s r ≤ n.val :=
    tcpPlacesNow_le.mpr ⟨places.le, fun e member slot _ gives => nomatch (quiet e member slot).symm.trans gives⟩
  exact made.placeMemory quiet row ▸ start.tcpEachHas fixed n counted row.val (inside.trans_le few)

/-- Why there is no place. -/
theorem MadeAsAsked.no_place {g : Program} {denied : Denied → Prop} {buffers : sockets.layout.TcpBuffers}
    (none_ : NoTcpPlace s r g denied buffers) :
    (∀ row : U32, row.val < s.tcpPlaces → TcpPlaceTaken g row ∨
      let has := rowPlaces p.tcp.fictionet_layer_tcpmemoryMemoryInst start.tcpArenas.rows row.val
      has.receive_bytes < buffers.receive_bytes ∨ has.send_bytes < buffers.send_bytes) ∨ TcpMisfit buffers := by
  cases none_ with
  | taken all =>
    refine .inl fun row inside => (all row (inside.trans_le (tcpPlacesNow_le.mp le_rfl).1)).imp_right fun small => ?_
    by_contra enough
    rw [not_or, not_lt, not_lt] at enough
    refine small ⟨StackAccept.placeMemory s r row, ?_⟩
    rw [TcpMemoryAt, made.keeps_memory fixed]
    exact ⟨rfl, made.placeMemory quiet row ▸ enough⟩
  | memory atOpen => exact nomatch (made.keeps_memory fixed).symm.trans atOpen
  | misfit no => exact .inr no

end StackAccept
