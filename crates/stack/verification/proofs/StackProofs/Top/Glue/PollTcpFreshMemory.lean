import StackProofs.Effect.SocketViewCalls
import StackProofs.Top.Glue.PollTcpSetsNamed

/-! # The memory that comes with a new socket

Where a row takes its memory at an open, `add_tcp` settles the row of the new socket with memory of the size that it is
asked for (`FreshMemory`). `listen`, `connect` and `set_options` bring no memory. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open Machines.Storage
open StackEffect (TcpTableSized)
open StackEffect.StorageSliceVec (TcpMemoryLaws memoryPlaces)
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer)
open TcpProtoSpec.HostCalls (RowPlaces)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory}

local notation "HostCalls" => List (TcpSettleCall × TcpSettleAnswer)

/-- The host settled the row at `at_` with new memory of the size `memory`. -/
def MemoryCame (calls : HostCalls) (at_ : Usize) (memory : RowPlaces) : Prop :=
  (.inr (.inl (at_, some memory)), .inr (.inl true)) ∈ calls

/-- No call brings memory. -/
def BringNone (calls : HostCalls) : Prop := ∀ c ∈ calls, ∀ at_ memory, c.1 ≠ .inr (.inl (at_, some memory))

section

variable {TM UM TE UE B G C O U P Rows Addr : Type} {tcp : sockets.TcpMemory TM TE B G C O}
  {udp : sockets.UdpMemory UM UE U P Rows Addr} {one two : sockets.tcp.TcpSockets TM TE B G C O}
  {ss after : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
  {handle : sockets.TcpHandle} {calls : HostCalls} {fresh : Option sockets.TcpHandle}
  {buffers : sockets.layout.TcpBuffers} {asked : Option sockets.layout.TcpBuffers}

/-- Memory came for the row of the new socket `fresh` alone, in the size `asked`. It did come where a row
takes its memory at an open. -/
structure FreshMemory (tcp : sockets.TcpMemory TM TE B G C O) (asked : Option sockets.layout.TcpBuffers) (calls : HostCalls)
    (fresh : Option sockets.TcpHandle) : Prop where
  forFresh : ∀ at_ memory, MemoryCame calls at_ memory → tcp.AT_OPEN = ok true ∧ ∃ h buffers places, fresh = some h ∧
    at_ = UScalar.cast .Usize h.row ∧ asked = some buffers ∧ sockets.layout.TcpPlaces.at_open buffers = ok places ∧ memory = memoryPlaces places
  brings : tcp.AT_OPEN = ok true → ∀ h, fresh = some h → ∃ memory, MemoryCame calls (UScalar.cast .Usize h.row) memory

theorem BringNone.unasked (none_ : BringNone calls) : FreshMemory tcp asked calls none :=
  ⟨fun at_ memory settled => (none_ _ settled at_ memory rfl).elim, nofun⟩

theorem PlainCalls.bring_none {run : Result HostCalls} (plain : PlainCalls (fun _ => False) run) (named : run = ok calls) :
    BringNone calls := fun c member at_ memory is => by
  have := plain calls named c member
  rw [is] at this
  exact this.1

/-- Memory that plain calls bring has no place, and is for a row that they settle. -/
theorem PlainCalls.came {settles : Usize → Prop} {run : Result HostCalls} {at_ : Usize} {memory : RowPlaces}
    (plain : PlainCalls settles run) (named : run = ok calls) (came : MemoryCame calls at_ memory) :
    settles at_ ∧ ¬ memory.HasMemory := plain calls named _ came

private theorem TcpUnopened.bring_none {asks slot aborts} {c : TcpSettleCall × TcpSettleAnswer}
    (unopened : TcpUnopened asks slot aborts c) (at_ : Usize) (memory : RowPlaces) : c.1 ≠ .inr (.inl (at_, some memory)) := by
  cases unopened <;> exact nofun

/-- The calls before an OPEN that was taken, that OPEN and its SETs. -/
private theorem opened_bring_none {who : fictionet_interface_streams.tcp.TcpName} {pre post : HostCalls} {asks slot aborts opened answer}
    (before : ∀ c ∈ pre, TcpUnopened asks slot aborts c)
    (later : ∀ c ∈ post, ∃ setting answer, c = (.inl (.Set who setting, tcpNoOctets), .inl (answer, []))) :
    BringNone (pre ++ [(.inl opened, answer)] ++ post) := by
  intro c member at_ memory
  rcases List.mem_append.mp member with early | late
  · rcases List.mem_append.mp early with early | here
    · exact (before c early).bring_none at_ memory
    · cases List.mem_singleton.mp here
      exact nofun
  · obtain ⟨_, _, rfl⟩ := later c late
    exact nofun

variable (entries : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
  tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
include entries

theorem tcp_set_options_bring_none {options answer}
    (run : sockets.tcp.TcpSockets.set_options tcp one handle options = ok (answer, two))
    (named : tcpSetOptionsCalls tcp one handle options = ok calls) : BringNone calls := by
  cases answer with
  | Err _ =>
    cases Library.ok_inj ((tcpSetOptionsCalls_refused entries run).symm.trans named)
    exact List.forall_mem_nil _
  | Ok _ =>
    obtain ⟨es, _, read, _⟩ := entries one.entries
    obtain ⟨-, -, -, -, -, slot, _, _, row, -, -, -, -, -, -, -, -, -, -, -, -, sets⟩ :=
      public_tcp_set_options_ok_entries entries run named read
    obtain ⟨_, e, held, _, here, _⟩ := tcpSockets_row_of_ok_iff.1 row
    cases Library.ok_inj (held.symm.trans read)
    have sets := sets e here
    cases opened : e.opened with
    | none =>
      rw [opened] at sets
      cases sets.1
      exact List.forall_mem_nil _
    | some _ =>
      rw [opened] at sets
      intro c member
      obtain ⟨_, _, rfl⟩ := sets.2 c member
      exact nofun

theorem tcp_listen_bring_none {endpoint answer}
    (run : sockets.tcp_calls.TcpSockets.listen tcp one handle endpoint = ok (answer, two))
    (named : tcpListenCalls tcp one handle endpoint = ok calls) : BringNone calls := by
  cases answer with
  | Err _ =>
    obtain ⟨_, _, _, _, unopened⟩ := public_tcp_listen_err_calls entries run named
    exact fun c member => have ⟨_, _, unopened⟩ := unopened c member; unopened.bring_none
  | Ok _ =>
    obtain ⟨es, _, read, _⟩ := entries one.entries
    obtain ⟨-, -, -, -, _, _, _, _, _, _, -, -, -, -, -, -, -, -, rfl, before, later, -⟩ :=
      public_tcp_listen_ok_entries entries run named read
    exact opened_bring_none (fun c mem => tcpUnopened_iff.mpr <|
      (before c mem).imp_right (.imp_left fun ⟨error, is⟩ => ⟨_, error, rfl, is⟩)) later

theorem tcp_connect_bring_none {i i' : ifaceOn! lm im} {remote endpoint answer}
    (run : sockets.tcp_calls.TcpSockets.connect tcp lm.mem im.mem one handle i remote endpoint = ok (answer, two, i'))
    (named : tcpConnectCalls tcp one handle i.cx i.stack remote endpoint = ok calls) : BringNone calls := by
  cases answer with
  | Err _ =>
    obtain ⟨_, _, _, _, unopened⟩ := public_tcp_connect_err_calls entries run named
    exact fun c member => have ⟨_, _, unopened⟩ := unopened c member; unopened.bring_none
  | Ok _ =>
    obtain ⟨es, _, read, _⟩ := entries one.entries
    obtain ⟨-, -, -, -, -, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, rfl, before, later, -⟩ :=
      public_tcp_connect_ok_entries entries run named read
    exact opened_bring_none (asks := fun _ => True) (fun c mem => tcpUnopened_iff.mpr <|
      (before c mem).imp_right (.imp_left fun ⟨_, error, is⟩ => ⟨_, error, trivial, is⟩)) later

variable (laws : TcpLayerTopInv.TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst) (memory : TcpMemoryLaws tcp)
  (sized : TcpTableSized tcp ss.tcp)
include laws memory sized

theorem add_tcp_fresh_memory {answer} (add : sockets.SocketSet.add_tcp tcp udp ss buffers = ok (answer, after))
    (named : tcpAddCalls tcp ss.tcp buffers = ok calls) (is : ∀ h, answer = .Ok h ↔ fresh = some h) :
    FreshMemory tcp (some buffers) calls fresh := by
  obtain ⟨_, _, found, _, -, made, row, ⟨given, refused⟩, -⟩ :=
    public_tcp_add_calls (laws := laws) (mtu := 0#u32) memory entries add
  cases Library.ok_inj (named.symm.trans made)
  cases row with
  | none stays => exact ⟨nofun, fun gives h has => nomatch (stays gives).symm.trans (given h ((is h).mpr has))⟩
  | @settled at_ places did gives asked =>
    refine ⟨fun _ _ settled => ?_, fun _ h has => ?_⟩
    · cases List.mem_singleton.mp settled
      cases answer with
      | Err e => exact nomatch refused sized e rfl
      | Ok h => exact ⟨gives, h, buffers, places, (is h).mp rfl, Option.some.inj (given h rfl), rfl, asked, rfl⟩
    · cases did with
      | false => exact nomatch given h ((is h).mpr has)
      | true => cases given h ((is h).mpr has); exact ⟨_, List.mem_singleton_self _⟩

end

end StackGlue.Poll
