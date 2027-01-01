import NetProofs.Lemmas.Calls.UdpRowHeld
import NetProofs.Top.Calls.BindUdp
import StackProofs.Top.Glue.PollPublicUdpRefitTold
import StackProofs.Top.Glue.PollPublicUdpSizesStay

/-! # The row of a `net.bind_udp`

Taken, the call answers the handle of a row that was not in use and that it names. Refused by
anything but `Full`, it took a row first: that row is free again when the call answers. Refused, it changes no other
socket. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll NetAccept

set_option autoImplicit false

namespace NetCalls

variable {p : PublicProfile} {named : LocalEnd} {buffers : UdpBuffers} {options : UdpOptions}
  {fromNew : MadeByNew options.ip_options} {before last : p.State}
  {m : PublicModel p} {calls : PublicTrace p before last}

/-- The socket that `net.bind_udp(local, buffers, options)` answers holds the handle of
a row that was not in use and that it names. It reads back its options. -/
theorem BindUdpCalls.names {socket : BoundSocket} (reached : PublicReached p before m)
    (made : BindUdpCalls named buffers options fromNew before calls (.Ok socket)) :
    (∃ entries final old new, UdpRowTurned .Named before.sockets.udp last.sockets.udp socket.h entries final old new) ∧
      UdpNames last.sockets.udp socket.h ∧
      sockets.udp_calls.UdpSockets.options p.udp last.sockets.udp socket.h = ok (.Ok options) := by
  cases made with
  | taken h minted next added kept changed _ _ last asked =>
    obtain ⟨entries, _, old, _, held⟩ := udp_row_held (udp_table_of reached) added
    obtain ⟨final, new, held, has⟩ := held.set_options (StackEffect.udp_view_set_options _ ▸ changed)
    have bound : p.udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref last.udp.entries = ok final := by
      rw [udp_bind_entries asked]; exact held.turned.left
    have found := udp_row_found bound held.turned.now held.tag
    refine ⟨⟨entries, final, old, new, { held.turned with left := bound }⟩,
      ⟨minted, found, final, new, bound, held.turned.now, held.turned.state⟩, ?_⟩
    obtain ⟨_, run, seen⟩ := udpSockets_options_returns p.storage.udpEntries last.udp h
    refine run.trans ?_
    cases seen with
    | stale refused => cases Library.ok_inj (refused.symm.trans found)
    | settings _ _ _ selected read there =>
      cases Library.ok_inj (selected.symm.trans found)
      cases Library.ok_inj (read.symm.trans bound)
      cases ((slice_getElem?_eq_val _ _).trans there).symm.trans held.turned.now
      rw [has rfl]

/-- The queues of the socket: those asked for, or, where rows keep theirs, some that are no smaller. -/
theorem BindUdpCalls.sized {socket : BoundSocket} (reached : PublicReached p before m)
    (made : BindUdpCalls named buffers options fromNew before calls (.Ok socket)) :
    ∃ sizes, fictionet_layer_udp.Udp.queue_sizes (udpMemOf p.udp) last.sockets.udp.udp (UScalar.cast .Usize socket.h.row) =
        ok (some sizes) ∧ (p.udp.AT_OPEN = ok true → sizes = ⟨buffers.datagrams, buffers.bytes⟩) ∧
      buffers.datagrams ≤ sizes.entries ∧ buffers.bytes ≤ sizes.payload_bytes := by
  cases made with
  | taken h minted next added kept changed _ _ last asked =>
    have laws := p.storage.udpLayer
    obtain ⟨add, ⟨_, occupied⟩, -⟩ :=
      socketSet_add_udp_native_exact laws p.storage.udpEntries p.storage.udpMemory (udp_table_of reached) added
    obtain ⟨-, -, slot, row, at_, there, has⟩ := add.opened p.storage.udpEntries laws p.storage.udpMemory (udp_table_of reached)
    obtain rfl : slot = UScalar.cast .Usize h.row := UScalar.eq_of_val_eq (at_.trans (U32.cast_Usize_val_eq _).symm)
    obtain ⟨sizes, read, asked_⟩ : ∃ sizes, fictionet_layer_udp.Udp.queue_sizes (udpMemOf p.udp) next.udp.udp
          (UScalar.cast .Usize h.row) = ok (some sizes) ∧
        (p.udp.AT_OPEN = ok true → sizes = ⟨buffers.datagrams, buffers.bytes⟩) ∧
        buffers.datagrams ≤ sizes.entries ∧ buffers.bytes ≤ sizes.payload_bytes := by
      rcases has with ⟨keeps, held, read, places, octets⟩ | ⟨_, has⟩
      · exact ⟨held, read, fun gives => (nomatch Library.ok_inj (keeps.symm.trans gives)), places, octets⟩
      · exact ⟨_, has.read there, fun _ => rfl, le_rfl, le_rfl⟩
    refine ⟨sizes, ?_, asked_⟩
    have steady := (udpSockets_set_options_steady p.storage.udpEntries occupied minted
      (StackEffect.udp_view_set_options _ ▸ changed)).trans
        (public_bind_steady minted asked)
    obtain ⟨_, now, same_⟩ := steady.sizes laws there
    exact same_.queue_sizes there now read

/-- What a refused `net.bind_udp` leaves: UDP's table alone may differ, and in it every socket stays. If the answer was not
`Full`, a row that was not in use is free, its generation one higher. -/
structure BindUdpLeaves (before last : p.State) (e : BindError) : Prop where
  iface : last.ifaceState = before.ifaceState
  onlyUdp : last.sockets = { before.sockets with udp := last.sockets.udp }
  beside : ∀ i, UdpSocketAt before.sockets.udp i → UdpSocketStays before.sockets.udp last.sockets.udp i
  freed : e ≠ .Full → ∃ h entries final old new,
    UdpRowTurned .Free before.sockets.udp last.sockets.udp h entries final old new

/-- The row that was tried is given back. -/
private theorem gives_back {tried : p.State} {left : p.Sockets} {h : sockets.UdpHandle} {e : BindError}
    {entries final old new answer} (core : tried.ifaceState = before.ifaceState)
    (onlyUdp : tried.sockets = { before.sockets with udp := tried.sockets.udp }) {m' : PublicModel p}
    (reached : PublicReached p tried m') (held : UdpRowHeld before.sockets.udp tried.sockets.udp h entries final old new)
    (minted : h.tag ≠ 0#u64) (remove : sockets.SocketSet.remove_udp p.tcp p.udp tried.sockets h = ok (answer, left)) :
    BindUdpLeaves before { tried with sockets := left } e :=
  have ⟨⟨final, new, freed⟩, beside⟩ := held.removed (udp_table_of reached) minted remove
  { iface := core, beside, freed := fun _ => ⟨h, entries, final, old, new, freed⟩
    onlyUdp := (socketSet_remove_udp_closes remove).2.trans (by rw [onlyUdp]) }

theorem BindUdpCalls.leaves {e : BindError} (reached : PublicReached p before m)
    (made : BindUdpCalls named buffers options fromNew before calls (.Err e)) : BindUdpLeaves before last e := by
  have only_ {next : p.Sockets} {answer} (added : sockets.SocketSet.add_udp p.tcp p.udp before.sockets buffers = ok (answer, next)) :=
    (socketSet_add_udp_native_exact p.storage.udpLayer p.storage.udpEntries p.storage.udpMemory (udp_table_of reached) added).2.2
  cases made with
  | full next added =>
    exact ⟨rfl, only_ added, fun _ at_ => (udp_add_beside (udp_table_of reached) added at_).1, fun other => absurd rfl other⟩
  | refusedOptions h minted next added e kept changed removed last remove
  | noPort h minted next added kept changed asks removed last remove =>
    obtain ⟨_, _, _, r2⟩ := public_call_steps (.addUdp buffers (.Ok h) next added) reached
    obtain ⟨_, _, _, r3⟩ := public_call_steps (.setUdpOptions h minted options fromNew _ kept changed) r2
    obtain ⟨_, _, _, _, held⟩ := udp_row_held (udp_table_of reached) added
    obtain ⟨_, _, held, -⟩ := held.set_options (StackEffect.udp_view_set_options _ ▸ changed)
    exact gives_back rfl (by rw [only_ added]) r3 held minted remove
  | refused h minted next added kept changed _ _ e tried asked removed last remove =>
    obtain ⟨_, _, _, r2⟩ := public_call_steps (.addUdp buffers (.Ok h) next added) reached
    obtain ⟨_, _, _, r3⟩ := public_call_steps (.setUdpOptions h minted options fromNew _ kept changed) r2
    obtain ⟨_, _, _, r4⟩ := public_call_steps (.bindUdp h minted _ _ tried asked) r3
    obtain ⟨_, _, _, _, held⟩ := udp_row_held (udp_table_of reached) added
    obtain ⟨_, _, held, -⟩ := held.set_options (StackEffect.udp_view_set_options _ ▸ changed)
    refine gives_back rfl ?_ r4 (held.bind_refused asked) minted remove
    obtain ⟨_, _, _, -, -, rfl⟩ := public_bind_of_run asked
    rw [only_ added]

end NetCalls
