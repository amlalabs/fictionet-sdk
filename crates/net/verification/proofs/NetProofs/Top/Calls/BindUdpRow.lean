import NetProofs.Lemmas.Calls.UdpRowFound
import NetProofs.Top.Calls.BindUdp

/-! # The row of a `net.bind_udp_with`

Taken, the call answers the handle of a row that was not in use and that it names. Refused by
anything but `Full`, it took a row first: that row is free again when the call answers, and the next
`net.bind_udp_with` can take it. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll

set_option autoImplicit false

namespace NetCalls

/-- The socket `net.bind_udp_with(local, options)` answers, on any network public calls reach, holds the handle of
a row that was not in use and that it names. -/
theorem bind_udp_with_names {p : PublicProfile} {T : Type} {into : core.convert.Into T NetAccept.LocalEnd}
    {«local» : T} {n n' : NetOf p} {dev : p.D} {m : PublicModel p} {options : sockets.udp.UdpOptions}
    {socket : fictionet_net.net.handles.UdpSocket}
    (reached : PublicReached p (stateOf n dev) m)
    (ran : fictionet_net.net.Net.bind_udp_with p.tcp p.udp p.link.mem p.ip.mem into n «local» options = ok (.Ok socket, n')) :
    (∃ entries final old new, UdpRowTurned .Named n.sockets.udp n'.sockets.udp socket.h entries final old new) ∧
      UdpNames n'.sockets.udp socket.h := by
  obtain ⟨_, _, calls, made⟩ := bind_udp_with (dev := dev) ran
  generalize after : stateOf n' dev = last at calls made
  generalize took : (core.result.Result.Ok socket : core.result.Result _ _) = answer at made
  have left : n'.sockets = last.sockets := by rw [← after]; rfl
  rw [left]
  cases made with
  | taken h minted next added kept changed _ _ last asked =>
    cases took
    obtain ⟨entries, _, old, _, held⟩ := udp_row_held (udp_table_of reached) added
    obtain ⟨final, new, held⟩ := held.set_options (StackEffect.udp_view_set_options _ ▸ changed)
    have bound : p.udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref last.udp.entries = ok final := by
      rw [udp_bind_entries asked]; exact held.turned.left
    exact ⟨⟨entries, final, old, new, { held.turned with left := bound }⟩, minted, udp_row_found bound held.turned.now held.tag, final, new, bound,
      held.turned.now, held.turned.state⟩
  | _ => cases took

/-- A `net.bind_udp_with` refused by anything but `Full` leaves a row that was not in use free, its
generation one higher. -/
theorem bind_udp_with_refused {p : PublicProfile} {T : Type} {into : core.convert.Into T NetAccept.LocalEnd}
    {«local» : T} {n n' : NetOf p} {dev : p.D} {m : PublicModel p} {options : sockets.udp.UdpOptions}
    {e : NetAccept.BindError}
    (reached : PublicReached p (stateOf n dev) m)
    (ran : fictionet_net.net.Net.bind_udp_with p.tcp p.udp p.link.mem p.ip.mem into n «local» options = ok (.Err e, n')) (row : e ≠ .Full) :
    ∃ h entries final old new, UdpRowTurned .Free n.sockets.udp n'.sockets.udp h entries final old new := by
  obtain ⟨_, _, calls, made⟩ := bind_udp_with (dev := dev) ran
  generalize after : stateOf n' dev = last at calls made
  generalize refused : (core.result.Result.Err e : core.result.Result _ _) = answer at made
  have left : n'.sockets = last.sockets := by rw [← after]; rfl
  rw [left]
  cases made with
  | full => cases refused; exact (row rfl).elim
  | taken => cases refused
  | refusedOptions h minted next added e' kept changed removed last remove =>
    obtain ⟨_, _, _, r2⟩ := public_call_steps (.addUdp (.Ok h) next added) reached
    obtain ⟨_, _, _, r3⟩ := public_call_steps (.setUdpOptions h minted options _ kept changed) r2
    obtain ⟨entries, _, old, _, held⟩ := udp_row_held (udp_table_of reached) added
    obtain ⟨_, _, held⟩ := held.set_options (StackEffect.udp_view_set_options _ ▸ changed)
    obtain ⟨final, new, freed⟩ := held.removed (udp_table_of r3) minted remove
    exact ⟨h, entries, final, old, new, freed⟩
  | noPort h minted next added kept changed _ removed last remove =>
    obtain ⟨_, _, _, r2⟩ := public_call_steps (.addUdp (.Ok h) next added) reached
    obtain ⟨_, _, _, r3⟩ := public_call_steps (.setUdpOptions h minted options _ kept changed) r2
    obtain ⟨entries, _, old, _, held⟩ := udp_row_held (udp_table_of reached) added
    obtain ⟨_, _, held⟩ := held.set_options (StackEffect.udp_view_set_options _ ▸ changed)
    obtain ⟨final, new, freed⟩ := held.removed (udp_table_of r3) minted remove
    exact ⟨h, entries, final, old, new, freed⟩
  | refused h minted next added kept changed _ _ e' tried asked removed last remove =>
    obtain ⟨_, _, _, r2⟩ := public_call_steps (.addUdp (.Ok h) next added) reached
    obtain ⟨_, _, _, r3⟩ := public_call_steps (.setUdpOptions h minted options _ kept changed) r2
    obtain ⟨_, _, _, r4⟩ := public_call_steps (.bindUdp h minted _ _ tried asked) r3
    obtain ⟨entries, _, old, _, held⟩ := udp_row_held (udp_table_of reached) added
    obtain ⟨_, _, held⟩ := held.set_options (StackEffect.udp_view_set_options _ ▸ changed)
    obtain ⟨final, new, freed⟩ := (held.bind_refused asked).removed (udp_table_of r4) minted remove
    exact ⟨h, entries, final, old, new, freed⟩

/-- `net.bind_udp_with` does not answer `Full` while a row is free and has a generation left. -/
theorem bind_udp_with_finds {p : PublicProfile} {T : Type} {into : core.convert.Into T NetAccept.LocalEnd}
    {«local» : T} {n n' : NetOf p} {dev : p.D} {m : PublicModel p} {options : sockets.udp.UdpOptions}
    {e : NetAccept.BindError}
    {entries : Slice sockets.UdpEntry} {r : U32} {free : sockets.UdpEntry}
    (reached : PublicReached p (stateOf n dev) m)
    (read : p.udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref n.sockets.udp.entries = ok entries)
    (here : entries[UScalar.cast .Usize r]? = some free) (state : free.state = .Free)
    (room : free.generation < core.num.U32.MAX)
    (ran : fictionet_net.net.Net.bind_udp_with p.tcp p.udp p.link.mem p.ip.mem into n «local» options = ok (.Err e, n')) : e ≠ .Full := by
  obtain ⟨_, _, calls, made⟩ := bind_udp_with (dev := dev) ran
  generalize stateOf n' dev = last at calls made
  generalize refused : (core.result.Result.Err e : core.result.Result _ _) = answer at made
  cases made with
  | full next added => exact (add_udp_finds (udp_table_of reached) added read here state room rfl).elim
  | taken => cases refused
  | refusedOptions | noPort => cases refused; nofun
  | refused _ _ _ _ _ _ _ _ e' => cases refused; cases e' <;> nofun

/-- The next `net.bind_udp_with` after a refused one is not refused by `Full`, if the row the first took
has a generation left. -/
theorem bind_udp_with_again {p : PublicProfile} {T S : Type} {into : core.convert.Into T NetAccept.LocalEnd}
    {intoAgain : core.convert.Into S NetAccept.LocalEnd} {«local» : T} {again : S}
    {n n' n'' : NetOf p} {dev : p.D} {m : PublicModel p} {options optionsAgain : sockets.udp.UdpOptions}
    {e e' : NetAccept.BindError}
    (reached : PublicReached p (stateOf n dev) m)
    (ran : fictionet_net.net.Net.bind_udp_with p.tcp p.udp p.link.mem p.ip.mem into n «local» options = ok (.Err e, n')) (row : e ≠ .Full)
    (ranAgain : fictionet_net.net.Net.bind_udp_with p.tcp p.udp p.link.mem p.ip.mem intoAgain n' again optionsAgain = ok (.Err e', n'')) :
    ∃ h entries final old new, UdpRowTurned .Free n.sockets.udp n'.sockets.udp h entries final old new ∧
      (new.generation < core.num.U32.MAX → e' ≠ .Full) := by
  obtain ⟨h, entries, final, old, new, turned⟩ := bind_udp_with_refused reached ran row
  obtain ⟨_, _, calls, _⟩ := bind_udp_with (dev := dev) ran
  obtain ⟨_, _, _, last⟩ := public_trace_replays public_call_steps calls reached
  exact ⟨h, entries, final, old, new, turned,
    fun room => bind_udp_with_finds last turned.left turned.now turned.state room ranAgain⟩

end NetCalls
