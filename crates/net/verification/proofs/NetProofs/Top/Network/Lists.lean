import NetProofs.Top.Calls.Lists
import NetProofs.Top.Calls.SetAddrs
import NetProofs.Top.RoutesPut
import StackProofs.Effect.Iface.TellsSockets
import StackProofs.Top.Glue.PollNativeConfigureRefused

/-! # The address and route lists of a network are the stack's

`ListsMeet` for the calls that run. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll NetCalls

set_option autoImplicit false

namespace NetAccept

variable {p : PublicProfile} {n next : NetOf p}

/-- A list of addresses that the interface refuses with nothing changed leaves the network as it was. -/
theorem addrs_not_given {cidrs : Slice Cidr}
    (gives : iface.InterfaceOf.give_ip_addrs p.link.mem p.ip.mem n.iface.core cidrs = ok (false, n.iface.core)) :
    nativeNetwork.setIpAddrs p n cidrs = ok (.Err (), n) := by
  refine (set_ip_addrs_eq n cidrs).trans ?_
  rw [StackEffect.set_ip_addrs_not_given gives, Std.bind_ok]
  rfl

/-- `refusedAddrs` for the call that runs. -/
theorem addrs_refused {cidrs : Slice Cidr} (ran : nativeNetwork.setIpAddrs p n cidrs = ok (.Err (), next)) : next = n := by
  obtain ⟨⟨taken, core, sockets⟩, set, rest⟩ := Library.bind_ok_inv ((set_ip_addrs_eq n cidrs).symm.trans ran)
  obtain ⟨answer, rfl⟩ := Library.ok_pair_inj rest
  obtain ⟨given, gives, ⟨rfl, rfl, rfl⟩ | ⟨rfl, -⟩⟩ := StackEffect.set_ip_addrs_ran set
  · have same : core = n.iface.core := by
      rcases set_ip_addrs_run gives with ⟨-, same⟩ | ⟨-, _, refused⟩ | ⟨no, -⟩ | ⟨no, -⟩
      · exact same
      · exact iface_configure_false_eq refused
      · cases no
      · cases no
    rw [same]
  · cases answer

/-- `tooManyRoutes` for the call that runs. -/
theorem too_many_routes {routes : Slice Route} (long : 8 < routes.length) :
    nativeNetwork.setRoutes p n routes = ok (.Err .TooMany, n) := by
  refine (set_routes_eq n routes).trans ?_
  rw [StackEffect.iface_set_routes_none (given_routes_of_refused.2 (.inl ((givenRoutes_too_long routes).2 long))), Std.bind_ok]
  simp [routesAccepted, long, withInterface]

theorem lists_meet : ListsMeet nativeNetwork where
  setIpAddrs _ n cidrs := set_ip_addrs_eq n cidrs
  tooManyAddrs _ _ cidrs long := addrs_not_given (set_ip_addrs_of_none ((IpGiven.given_addrs_of_spec cidrs).1 long))
  refusedAddrs _ _ _ _ ran := addrs_refused ran
  setRoutes := set_routes_runs
  routesPut := set_routes_puts
  noneWait := none_wait
  routesReturn := set_routes_returns
  tooManyRoutes _ _ _ long := too_many_routes long
  routesFit _ _ _ _ _ ran := set_routes_refused ran
  ipAddrs p n := by
    obtain ⟨held, asked, -⟩ := StackEffect.interface_ip_addrs_reads n.iface.core
    exact ⟨held, asked, asked⟩
  routes p n := by
    obtain ⟨given, _, shown, asked, answered, read, same⟩ := routes_read n
    exact ⟨given, shown, asked, by simp only [nativeNetwork, answered, Std.bind_ok, read], same⟩

#print axioms lists_meet

end NetAccept
