import NetProofs.Lemmas.Calls.ForStack
import NetProofs.Lemmas.Calls.Live
import NetProofs.Lemmas.Calls.UdpRowFound
import NetProofs.Top.Calls.BindUdpRow
import NetProofs.Top.OpenCalls
import StackProofs.Effect.SocketViewCalls
import StackProofs.Top.Accept.UdpFits
import StackProofs.Top.Glue.PollPublicUdpBoundStatus

/-! # The socket that `bind_udp` gives

The clause `binds` of `OpensMeet`, for the call that runs: the socket is new, open and bound where the program named, and
it has the queues and the options asked for. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackEffect StackGlue.Poll NetCalls

set_option autoImplicit false

namespace NetAccept

variable {p : PublicProfile} {n left : NetOf p} {dev : p.D} {m : PublicModel p} {buffers : UdpBuffers}

/-- A handle whose row was not in use named no socket: such a row has the tag 0. -/
private theorem no_udp {h : sockets.UdpHandle} {entries : Slice sockets.UdpEntry} {old : sockets.UdpEntry}
    (reached : PublicReached p (stateOf n dev) m) (minted : h.tag ≠ 0#u64)
    (read : p.udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref n.sockets.udp.entries = ok entries)
    (was : entries[UScalar.cast .Usize h.row]?.getD .EMPTY = old) (unnamed : old.state ≠ .Named) : NoUdp n h := by
  obtain ⟨held, readHeld, length, _, each⟩ := (udp_table_of reached).backing
  cases Library.ok_inj (readHeld.symm.trans read)
  obtain ⟨looked, readLooked, found⟩ := udpSockets_lookup p.storage.udpEntries n.sockets.udp h
  cases Library.ok_inj (readLooked.symm.trans read)
  obtain ⟨answer, told, observed⟩ :=
    udpSockets_status_returns p.storage.udpEntries p.storage.udpLayer reached.udpQueuesRead h
  rcases found with ⟨refused, _⟩ | ⟨slot, entry, selected, place, there, tag⟩
  · cases observed with
    | stale => exact told
    | missing _ selected => cases Library.ok_inj (refused.symm.trans selected)
    | socket _ _ _ _ _ _ _ _ _ _ _ at_ => cases Library.ok_inj (refused.symm.trans at_.selected)
  · have same : (UScalar.cast .Usize h.row : Usize).val = slot.val := by rw [place]; scalar_tac
    rw [slice_getElem?_eq_val, same, there] at was
    obtain rfl : entry = old := was
    have kind := each slot entry (by rw [← length]; exact (List.getElem?_eq_some_iff.mp there).1)
      ((slice_getElem?_eq_val _ _).trans there)
    have blank : entry.tag = 0#u64 := by
      cases state : entry.state with
      | Named => exact absurd state unnamed
      | Free | Leaving => rw [state] at kind; exact kind.1
    exact absurd (tag.symm.trans blank) minted

/-- Where the rows keep their queues, an add takes the smallest that was free and large enough. -/
private theorem _root_.NetCalls.BindUdpCalls.picks {named : LocalEnd} {options : UdpOptions}
    {fromNew : MadeByNew options.ip_options} {last : p.State}
    {calls : PublicTrace p (stateOf n dev) last} {socket : BoundSocket} (reached : PublicReached p (stateOf n dev) m)
    (made : BindUdpCalls named buffers options fromNew (stateOf n dev) calls (.Ok socket)) :
    UdpPicked n buffers socket.h.row.val := by
  intro keeps
  cases made with
  | taken h _ next added =>
  have laws := p.storage.udpLayer
  obtain ⟨add, -⟩ :=
    socketSet_add_udp_native_exact laws p.storage.udpEntries p.storage.udpMemory (udp_table_of reached) added
  generalize next.udp = after at add
  cases add with
  | named asked _ sweep found _ _ _ named =>
    cases Library.ok_inj asked
    obtain ⟨_, again, _, _, occupied, -⟩ :=
      udpSockets_sweep_leaving_table laws p.storage.udpEntries p.storage.udpMemory (udp_table_of reached)
    cases Library.ok_inj (sweep.symm.trans again)
    obtain ⟨size, suits, least⟩ := udpSockets_free_row_picked laws occupied (found.looked keeps)
    cases named with
    | named row =>
      have at_ := (congrArg UScalar.val row).trans (U32.cast_Usize_val_eq _)
      refine ⟨size, at_ ▸ (udp_suits_iff reached sweep keeps).mpr suits, fun other held suits_ apart => ?_⟩
      obtain ⟨_, _, _, _, _, _, ⟨i, rfl, _⟩, _⟩ := id suits_
      obtain ⟨more, first⟩ := least i held ((udp_suits_iff reached sweep keeps).mp suits_)
      simp only [UdpSmaller, UScalar.lt_equiv, UScalar.eq_equiv] at at_ apart more first ⊢
      omega

/-- The socket is open where the program named. -/
private theorem _root_.NetCalls.BindUdpCalls.bound {named : LocalEnd} {options : UdpOptions}
    {fromNew : MadeByNew options.ip_options} {before last : p.State}
    {calls : PublicTrace p before last} {socket : BoundSocket} (reached : PublicReached p before m)
    (made : BindUdpCalls named buffers options fromNew before calls (.Ok socket)) : options.hop_limit ≠ some 0#u8 ∧
      ∃ s, sockets.udp_calls.UdpSockets.status p.udp last.sockets.udp socket.h = ok (.Ok s) ∧ s.is_open = true ∧
        s.endpoint.port ≠ 0#u16 ∧ (∀ port, named.port = .Number port → s.endpoint.port = port) ∧
        s.endpoint.address = named.address := by
  have found := (made.names reached).2.1.found
  cases made with
  | taken h minted next added kept changed given asks last asked =>
    obtain ⟨_, _, _, r2⟩ := public_call_steps (.addUdp buffers _ next added) reached
    obtain ⟨_, _, _, r3⟩ := public_call_steps (.setUdpOptions h minted options fromNew _ kept changed) r2
    obtain ⟨_, _, _, r4⟩ := public_call_steps (.bindUdp h minted _ _ last asked) r3
    obtain ⟨_, _, _, _, bind, rfl⟩ := public_bind_of_run asked
    obtain ⟨status, told, isOpen, nonzero, port, address⟩ := udp_bind_status r4 bind found
    obtain ⟨where_, any, number⟩ := forStack_port asks
    refine ⟨?_, status, told, isOpen, nonzero,
      fun q same => (port (by rw [Ne, any, same]; nofun)).trans (number q same), address.trans where_⟩
    cases (udp_set_options_of_run p.storage.udpEntries (StackEffect.udp_view_set_options _ ▸ changed)).1
    assumption

theorem bind_udp_binds {T : Type} {into : core.convert.Into T LocalEnd} {at_ : T} {options : UdpOptions}
    {named : LocalEnd} {socket : BoundSocket} (reached : Reached n)
    (fromNew : MadeByNew options.ip_options) (converted : into.into at_ = ok named)
    (ran : nativeOpens.bindUdp p into n at_ buffers options = ok (.Ok socket, left)) :
    options.hop_limit ≠ some 0#u8 ∧ StackAccept.UdpBuffersFit buffers ∧ NoUdp n socket.h ∧
      UdpPicked n buffers socket.h.row.val ∧ UdpHas left socket.h.row.val buffers ∧ UdpReads left socket.h options ∧
      UdpIs left socket.h fun s => s.is_open = true ∧ s.endpoint.port ≠ 0#u16 ∧
        (∀ port, named.port = .Number port → s.endpoint.port = port) ∧
        (s.endpoint.address = named.address ∨
          s.endpoint.address = none ∧ ∃ a, named.address = some a ∧ Unspecified a) := by
  obtain ⟨dev, m, first, _⟩ := reached.live
  obtain ⟨_, again, made⟩ := bind_udp (dev := dev) fromNew ran
  cases Library.ok_inj (again.symm.trans converted)
  split at made
  · cases made.1
  next fit =>
  obtain ⟨_, made⟩ := made
  obtain ⟨⟨_, _, _, _, turned⟩, names, reads⟩ := made.names first
  obtain ⟨sizes, has, asked⟩ := made.sized first
  obtain ⟨hops, status, told, isOpen, nonzero, port, address⟩ := made.bound first
  exact ⟨hops, not_not.mp fit, no_udp first names.tag turned.read turned.was turned.unnamed, made.picks first,
    ⟨sizes, ⟨_, U32.cast_Usize_val_eq _, has⟩, asked⟩, reads, status, told, isOpen, nonzero, port, .inl address⟩

end NetAccept
