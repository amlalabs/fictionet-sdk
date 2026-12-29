import NetProofs.Acceptance.OpenCalls
import NetProofs.Lemmas.Calls.Joined
import NetProofs.Lemmas.Calls.Live
import NetProofs.Lemmas.Calls.TcpNames
import StackProofs.Top.Glue.PollReturnsConfigure
import StackProofs.Top.Accept.RoutesApplied

/-! # The network once the routes set since the last poll are in force

`connect_with` puts them in force before it opens. The network is then one the program could have by its own calls, with
the same sockets, addresses and routes. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll StackAccept NetCalls

set_option autoImplicit false

namespace NetAccept

variable {p : PublicProfile} {n asked : NetOf p} {dev : p.D}

theorem routed_applied (ran : routed n = ok asked) :
    RoutesApplied (stateOf n dev) (stateOf asked dev) := by
  obtain ⟨⟨_, _⟩, applied, ran⟩ := Library.bind_ok_inv ran
  cases Library.ok_inj ran
  exact routes_applied applied

theorem Reached.after_routed (reached : Reached n) (ran : routed n = ok asked) : Reached asked := by
  obtain ⟨dev, initial, ⟨start⟩, ⟨calls⟩⟩ := reached
  obtain ⟨more, -⟩ := (routed_applied ran).calls
  exact ⟨dev, initial, ⟨start⟩, ⟨joined calls more⟩⟩

theorem ReachedInConnects.after_routed {limit : Nat} (reached : ReachedInConnects n limit) (ran : routed n = ok asked) :
    ReachedInConnects asked limit := by
  obtain ⟨dev, initial, ⟨start⟩, calls, few⟩ := reached
  obtain ⟨more, none_⟩ := (routed_applied ran).calls
  exact ⟨dev, initial, ⟨start⟩, joined calls more, by rwa [joined_portDraws, none_, Nat.add_zero]⟩

theorem Reached.routed_returns (reached : Reached n) (set : AddressesSet p) : ∃ asked, routed n = ok asked := by
  obtain ⟨_, _, live, _⟩ := reached.live
  obtain ⟨_, _, applied⟩ := live.applyRoutes_returns set
  have applied : iface.InterfaceOf.apply_routes p.link.mem p.tcp p.udp n.iface.core n.sockets = _ := applied
  exact ⟨_, by rw [routed, applied, Std.bind_ok, Std.uncurry_apply_pair]⟩

/-- The rows are in use as they were, so a row free then was free before. -/
theorem _root_.NetCalls.TcpOpened.before_routed {left : p.TcpTable} {h : sockets.TcpHandle}
    (applied : RoutesApplied (stateOf n dev) (stateOf asked dev)) {held : Slice sockets.TcpEntry}
    (read : p.tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref n.sockets.tcp.entries = ok held)
    (opened : TcpOpened asked.sockets.tcp left h) : TcpOpened n.sockets.tcp left h where
  free := by
    obtain ⟨_, _, readAfter, now, free⟩ := opened.free
    obtain ⟨_, again, length, same⟩ := applied.entries held read
    cases Library.ok_inj (again.symm.trans readAfter)
    have inside := Nat.lt_of_lt_of_eq (List.getElem?_eq_some_iff.mp ((slice_getElem?_eq_val _ _).symm.trans now)).1 length
    have was := (slice_getElem?_eq_val held _).trans (List.getElem?_eq_getElem inside)
    exact ⟨held, _, read, was, (same _ _ _ was now).1.symm.trans free⟩
  names := opened.names
  others _ names := opened.others _ (names.kept (.of_meta applied.entries))

end NetAccept
