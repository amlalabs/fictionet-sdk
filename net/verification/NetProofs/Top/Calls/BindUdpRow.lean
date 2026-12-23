import NetProofs.Lemmas.Calls.UdpRowFound
import NetProofs.Top.Calls.BindUdp

/-! # The row of a `net.bind_udp`

Taken, the call answers the handle of a row that was not in use and that it names. Refused by
anything but `Full`, it took a row first: that row is free again when the call answers, and the next
`net.bind_udp` can take it. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll

set_option autoImplicit false

namespace NetCalls

/-- The socket `net.bind_udp(local)` answers, on any network public calls reach, holds the handle of
a row that was not in use and that it names. -/
theorem bind_udp_names {p : PublicProfile} {T : Type} {into : core.convert.Into T fictionet_net.wire.IpListenEndpoint}
    {«local» : T} {n n' : NetOf p} {dev : p.D} {m : PublicModel p} {socket : fictionet_net.net.handles.UdpSocket}
    (reached : PublicReached p (stateOf n dev) m)
    (ran : fictionet_net.net.Net.bind_udp p.tcp p.udp into n «local» = ok (.Ok socket, n')) :
    (∃ entries final old new, UdpRowTurned .Named n.sockets.udp n'.sockets.udp socket.h entries final old new) ∧
      UdpNames n'.sockets.udp socket.h := by
  obtain ⟨_, _, calls, made⟩ := bind_udp (dev := dev) ran
  generalize after : stateOf n' dev = last at calls made
  generalize took : (core.result.Result.Ok socket : core.result.Result _ _) = answer at made
  have left : n'.sockets = last.sockets := by rw [← after]; rfl
  rw [left]
  cases made with
  | taken synced sync h minted next added options read kept changed last asked =>
    cases took
    obtain ⟨_, _, _, r1⟩ := public_call_steps (.syncSockets synced sync) reached
    obtain ⟨_, _, _, _, held⟩ := udp_row_held (udp_table_of r1) added
    obtain ⟨final, new, held⟩ := held.set_options changed
    have bound : p.udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref last.entries = ok final := by
      rw [udp_bind_entries asked]; exact held.turned.left
    obtain ⟨entries, start, _⟩ := (udp_table_of reached).backing
    obtain ⟨_, start', same⟩ := sync_sockets_use sync start
    cases Library.ok_inj (start'.symm.trans held.turned.read)
    obtain ⟨old, turned⟩ := UdpRowTurned.earlier { held.turned with left := bound } start same
    exact ⟨⟨entries, final, old, new, turned⟩, minted, udp_row_found bound held.turned.now held.tag, final, new, bound,
      held.turned.now, held.turned.state⟩
  | _ => cases took

/-- A `net.bind_udp` refused by anything but `Full` leaves a row that was not in use free, its
generation one higher. -/
theorem bind_udp_refused {p : PublicProfile} {T : Type} {into : core.convert.Into T fictionet_net.wire.IpListenEndpoint}
    {«local» : T} {n n' : NetOf p} {dev : p.D} {m : PublicModel p} {e : fictionet_net.net.error.Error}
    (reached : PublicReached p (stateOf n dev) m)
    (ran : fictionet_net.net.Net.bind_udp p.tcp p.udp into n «local» = ok (.Err e, n')) (row : e ≠ .Full) :
    ∃ h entries final old new, UdpRowTurned .Free n.sockets.udp n'.sockets.udp h entries final old new := by
  obtain ⟨_, _, calls, made⟩ := bind_udp (dev := dev) ran
  generalize after : stateOf n' dev = last at calls made
  generalize refused : (core.result.Result.Err e : core.result.Result _ _) = answer at made
  have left : n'.sockets = last.sockets := by rw [← after]; rfl
  rw [left]
  cases made with
  | full => cases refused; exact (row rfl).elim
  | taken => cases refused
  | refused synced sync h minted next added options read kept changed e' tried asked removed last remove =>
    obtain ⟨_, _, _, r1⟩ := public_call_steps (.syncSockets synced sync) reached
    obtain ⟨_, _, _, r2⟩ := public_call_steps (.addUdp (.Ok h) next added) r1
    obtain ⟨_, _, _, r3⟩ := public_call_steps (.setUdpOptions h minted options _ kept changed) r2
    obtain ⟨_, _, _, r4⟩ := public_call_steps (.bindUdp h minted _ _ tried asked) r3
    obtain ⟨_, _, _, _, held⟩ := udp_row_held (udp_table_of r1) added
    obtain ⟨_, _, held⟩ := held.set_options changed
    obtain ⟨final, new, freed⟩ := (held.bind_refused asked).removed (udp_table_of r4) minted remove
    obtain ⟨entries, start, _⟩ := (udp_table_of reached).backing
    obtain ⟨_, start', same⟩ := sync_sockets_use sync start
    cases Library.ok_inj (start'.symm.trans freed.read)
    obtain ⟨old, turned⟩ := freed.earlier start same
    exact ⟨h, entries, final, old, new, turned⟩

/-- `net.bind_udp` does not answer `Full` while a row is free and has a generation left. -/
theorem bind_udp_finds {p : PublicProfile} {T : Type} {into : core.convert.Into T fictionet_net.wire.IpListenEndpoint}
    {«local» : T} {n n' : NetOf p} {dev : p.D} {m : PublicModel p} {e : fictionet_net.net.error.Error}
    {entries : Slice sockets.UdpEntry} {r : U32} {free : sockets.UdpEntry}
    (reached : PublicReached p (stateOf n dev) m)
    (read : p.udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref n.sockets.udp.entries = ok entries)
    (here : entries[UScalar.cast .Usize r]? = some free) (state : free.state = .Free)
    (room : free.generation < core.num.U32.MAX)
    (ran : fictionet_net.net.Net.bind_udp p.tcp p.udp into n «local» = ok (.Err e, n')) : e ≠ .Full := by
  obtain ⟨_, _, calls, made⟩ := bind_udp (dev := dev) ran
  generalize stateOf n' dev = last at calls made
  generalize refused : (core.result.Result.Err e : core.result.Result _ _) = answer at made
  cases made with
  | full synced sync next added =>
    obtain ⟨_, _, _, r1⟩ := public_call_steps (.syncSockets synced sync) reached
    obtain ⟨mid, midRead, same⟩ := sync_sockets_use sync read
    have there := same (UScalar.cast .Usize r)
    rw [here, Option.map_some, Option.map_eq_some_iff] at there
    obtain ⟨e', at_, eq⟩ := there
    obtain ⟨stateEq, more⟩ := Prod.mk.inj eq
    obtain ⟨generationEq, _⟩ := Prod.mk.inj more
    exact (add_udp_finds (udp_table_of r1) added midRead at_ (stateEq.trans state) (generationEq ▸ room) rfl).elim
  | taken => cases refused
  | refused _ _ _ _ _ _ _ _ _ _ e' => cases refused; cases e' <;> nofun

/-- The next `net.bind_udp` after a refused one is not refused by `Full`, if the row the first took
has a generation left. -/
theorem bind_udp_again {p : PublicProfile} {T S : Type} {into : core.convert.Into T fictionet_net.wire.IpListenEndpoint}
    {intoAgain : core.convert.Into S fictionet_net.wire.IpListenEndpoint} {«local» : T} {again : S}
    {n n' n'' : NetOf p} {dev : p.D} {m : PublicModel p} {e e' : fictionet_net.net.error.Error}
    (reached : PublicReached p (stateOf n dev) m)
    (ran : fictionet_net.net.Net.bind_udp p.tcp p.udp into n «local» = ok (.Err e, n')) (row : e ≠ .Full)
    (ranAgain : fictionet_net.net.Net.bind_udp p.tcp p.udp intoAgain n' again = ok (.Err e', n'')) :
    ∃ h entries final old new, UdpRowTurned .Free n.sockets.udp n'.sockets.udp h entries final old new ∧
      (new.generation < core.num.U32.MAX → e' ≠ .Full) := by
  obtain ⟨h, entries, final, old, new, turned⟩ := bind_udp_refused reached ran row
  obtain ⟨_, _, calls, _⟩ := bind_udp (dev := dev) ran
  obtain ⟨_, _, _, last⟩ := public_trace_replays public_call_steps calls reached
  exact ⟨h, entries, final, old, new, turned,
    fun room => bind_udp_finds last turned.left turned.now turned.state room ranAgain⟩

end NetCalls
