import StackProofs.Top.Glue.PollPublicReachedSettingsSteps
import StackProofs.Effect.AddTcp
import StackProofs.Effect.Stack.SocketSetNew
import StackProofs.Effect.Sockets.TcpEntriesMatch

/-! # After any sequence of calls the handle `tcp_at` gives has a tag other than 0

`TcpNamedTagged` says that every entry in use has a tag other than 0, and so has the handle that comes next in the list of
a listener. A new socket set has no entry in use, and every public call keeps the fact. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

local macro "pop" h:ident : tactic =>
  `(tactic| obtain ⟨_, _, $h⟩ := Library.bind_ok_inv $h)

variable {TM UM TE UE B G C O U P Rows Addr : Type}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O

/-- An entry in use has a tag other than 0, and so has the handle that comes after it in the list of its listener. -/
structure TcpEntryTagged (entry : sockets.TcpEntry) : Prop where
  tag : entry.state = .Named → entry.tag ≠ 0#u64
  next : ∀ h, entry.next = some h → h.tag ≠ 0#u64

/-- Every entry of the table is so. -/
structure TcpNamedTagged (tcp : sockets.TcpMemory TM TE B G C O) (table : TcpSocks) : Prop where
  each : ∀ entries, tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref table.entries = ok entries →
    ∀ (i : Nat) (entry : sockets.TcpEntry), entries.val[i]? = some entry → TcpEntryTagged entry

variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

/-- The one that comes after a socket has a tag other than 0. -/
theorem TcpNamedTagged.next_of {table : TcpSocks} (tagged : TcpNamedTagged tcp table) {h k : sockets.TcpHandle}
    (run : sockets.tcp_calls.TcpSockets.next_of tcp table h = ok (some k)) : k.tag ≠ 0#u64 := by
  obtain ⟨found, row, run⟩ := Library.bind_ok_inv run
  cases found with
  | Err _ => cases Library.ok_inj run
  | Ok slot =>
    obtain ⟨entries, read, run⟩ := Library.bind_ok_inv run
    cases here : entries[slot]? with
    | none => simp only [core.slice.Slice.get, here, Std.bind_ok] at run; cases Library.ok_inj run
    | some e =>
      simp only [core.slice.Slice.get, here, Std.bind_ok] at run
      exact (tagged.each _ read slot.val e ((slice_getElem?_eq_val _ _).symm.trans here)).next k (Library.ok_inj run)

variable (entriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
  tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
include entriesLaw

private theorem TcpNamedTagged.written {before after : TcpSocks} (table : TcpNamedTagged tcp before)
    {entries : Slice sockets.TcpEntry} {back : Slice sockets.TcpEntry → TE} {slot : Usize}
    {next : Option sockets.TcpEntry}
    (lent : tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst.as_mut before.entries = ok (entries, back))
    (gave : after.entries = back (entries.set_opt slot next))
    (left : ∀ new, next = some new → (∀ old, entries[slot]? = some old → TcpEntryTagged old) → TcpEntryTagged new) :
    TcpNamedTagged tcp after := by
  obtain ⟨actual, restore, readBefore, native, readBack⟩ := entriesLaw before.entries
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (native.symm.trans lent)
  refine ⟨fun finish read i entry found => ?_⟩
  rw [gave] at read
  obtain rfl := Library.ok_inj (read.symm.trans (readBack _ (by simp [Slice.length])))
  rw [Slice.set_opt_val_eq] at found
  cases next with
  | none =>
    rw [list_set_opt_none] at found
    exact table.each _ readBefore i entry found
  | some new =>
    rw [list_set_opt_some, List.getElem?_set] at found
    split at found
    · split at found
      · cases Option.some.inj found
        exact left _ rfl fun old at_ => table.each _ readBefore slot.val old at_
      · cases found
    · exact table.each _ readBefore i entry found

theorem tcpNamedTagged_frame : TcpSettingsFrame tcp (TcpNamedTagged tcp) where
  same table kept := ⟨by rw [kept]; exact table.each⟩
  forgot rooms table := ⟨fun final read i entry found => by
    obtain ⟨_, _, was, now, _, same⟩ := rooms.read entriesLaw
    cases Library.ok_inj (now.symm.trans read)
    obtain ⟨_, at_, rfl⟩ := same i entry found
    obtain ⟨tag, next⟩ := table.each _ was i _ at_
    exact ⟨tag, next⟩⟩
  written table lent left := table.written entriesLaw lent rfl fun new eq old => by
    rcases left new eq with ⟨_, nonzero, none_⟩ | ⟨e, at_, _, kept, after⟩
    · exact ⟨fun _ => nonzero, fun _ is => nomatch none_.symm.trans is⟩
    · exact ⟨fun state => (kept state).2 ▸ (old e at_).tag (kept state).1, fun h is => (after h is).elim ((old e at_).next h) id⟩
  grown table grown := ⟨fun final read i entry found => by
    rcases grown.entry entriesLaw read found with ⟨_, was, at_⟩ | rfl
    · exact table.each _ was i entry at_
    · rw [sockets.TcpEntry.EMPTY]
      exact ⟨nofun, nofun⟩⟩

theorem tcpNamedTagged_set : TcpSettingsSet tcp (TcpNamedTagged tcp) := by
  intro before after handle options answer run table
  rcases tcpSockets_set_options_written run with same | ⟨_, _, _, _, lent, gave, left⟩
  · exact ⟨by rw [same]; exact table.each⟩
  · exact table.written entriesLaw lent gave fun new eq old => by
      obtain ⟨e, _, here, rfl⟩ := left new eq
      exact ⟨(old e here).tag, (old e here).next⟩

/-- So the handles of a listener have a tag other than 0 at each step of a call on it. -/
theorem tcpNamedTagged_names (laws : TcpLayerTopInv.TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst)
    (memory : StackEffect.StorageSliceVec.TcpMemoryLaws tcp) :
    ListenerNames tcp udp (·.tag ≠ 0#u64) fun ss => TcpNamedTagged tcp ss.tcp where
  step := (tcpNamedTagged_frame entriesLaw).listener_step (tcpNamedTagged_set entriesLaw) laws memory
  added _ ran := (StackEffect.add_tcp_named entriesLaw ran).1
  follows tagged := tagged.next_of

/-- A new socket set has no TCP entry in use. -/
theorem socketSet_new_tcp_named_tagged {id : U32} {tcpHost : fictionet_layer_tcp.Tcp TM B G C O} {tcpEntries : TE}
    {udpLayer : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE} {start : Socks}
    (constructed : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpLayer, udpEntries) =
      ok (.Ok start)) : TcpNamedTagged tcp start.tcp := by
  obtain ⟨_, _, t, _, _, _, _, _, made, madeU, reset, _, _, _, _, _, _, _, _, _, rfl⟩ :=
    StackEffect.socketSet_new_ok_iff.mp constructed
  obtain rfl := Library.ok_inj made
  obtain rfl := Library.ok_inj madeU
  obtain ⟨fresh, _, readFresh, _, _, empty⟩ := StackEffect.tcpSockets_entries_match_true entriesLaw reset
  refine ⟨fun finish read i entry found => ?_⟩
  obtain rfl := Library.ok_inj (read.symm.trans readFresh)
  rw [empty i entry found, sockets.TcpEntry.EMPTY]
  exact ⟨nofun, nofun⟩

#print axioms socketSet_new_tcp_named_tagged
end StackGlue.Poll
