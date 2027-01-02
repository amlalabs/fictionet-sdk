import NetProofs.Lemmas.NewNetwork.Conditions
import NetProofs.Lemmas.NewNetwork.Settings
import NetProofs.Lemmas.NewNetwork.Sizes
import NetProofs.Top.Calls.Build

/-! # A new network is as asked

`NetProofs/Acceptance/NewNetwork.lean` has the statement and what it leaves
out. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll
open SameVec (thenOk)

set_option autoImplicit false

namespace NetAccept

private theorem no_network {α ε : Type} {why : ε} {P : α → Prop} :
    ∀ made, (core.result.Result.Err why : core.result.Result α ε) = .Ok made → P made := by
  intro _ none_
  cases none_

private theorem this_network {α ε : Type} {net : α} {P : α → Prop} (is : P net) :
    ∀ made, (core.result.Result.Ok net : core.result.Result α ε) = .Ok made → P made := by
  rintro _ ⟨⟩
  exact is

universe u

variable {A B D G : Type} {H : Type u} {acquire : Bool} {driver : device.Device D}
  {heap : fictionet_net.iface.heap.Heap H B} {log : H → List Event} {later : fictionet_net.iface.heap.Heap G B} {dev : D} {caps : device.DeviceCapabilities}

/-- `Builder::build_on` with no number of octets, on a heap of any allocator. -/
private theorem builds (keeps : Keeps heap log) (grows : Grows later) (capable : driver.capabilities dev = ok caps) (b : Builder A acquire)
    (limits : NetLimits) (h : H) (g : G × G × G) (now : fictionet_core.Time) : Builds driver grows log b limits caps h g dev now
      (fictionet_net.net.builder.Builder.build_on driver heap later b limits none h g dev now) := by
  have untouched : log h = log h ++ [] := (List.append_nil _).symm
  rcases NetCalls.build_cases keeps grows g capable b limits now h with ⟨no, run⟩ | ⟨suits, rest⟩
  · exact ⟨_, h, [], run, untouched, ⟨fun serves => no ((serves_iff _ _).mpr serves), rfl⟩, no_network⟩
  have device := (serves_iff _ _).mp suits
  rcases rest with ⟨no, run⟩ | ⟨no, run⟩ | ⟨taken, fits, _, _, h', ⟨⟨⟨events, did, gaveUp⟩, -⟩, run⟩ |
    ⟨link, ip, memory, newLink, newIp, fresh, ⟨⟨events, did, granted, owns⟩, -⟩, rest⟩⟩
  · exact ⟨_, h, [], run, untouched, ⟨device, no, rfl⟩, no_network⟩
  · exact ⟨_, h, [], run, untouched, ⟨device, no, rfl⟩, no_network⟩
  · exact ⟨_, h', events, run, did, ⟨device, taken, fits, gaveUp⟩, no_network⟩
  rcases rest with ⟨no, run⟩ | ⟨numbered, net, run, start, asked⟩
  · exact ⟨_, h', events, run, did, ⟨device, taken, fits, fun rows => no rows,
      granted⟩, no_network⟩
  · exact ⟨_, h', events, run, did, ⟨device, taken, fits, numbered, granted⟩,
      this_network ⟨link, ip, memory, newLink, newIp, fresh, owns, start, asked⟩⟩

/-- `Builder::build_from` is `Builder::build_on` on one group of each kind of socket, with the default sizes. -/
private theorem build_from_eq {b : Builder (NetCapacity B) acquire} {h : H} {g : G × G × G} {now : fictionet_core.Time} :
    fictionet_net.net.builder.BuilderCapacityACQUIRE.build_from driver heap later b h g dev now =
      fictionet_net.net.builder.Builder.build_on driver heap later b (limitsOf b.memory) none h g dev now :=
  thenOk settings_kept.{0}.tcpBuffers (thenOk settings_kept.{0}.udpBuffers (thenOk rfl (thenOk rfl rfl)))

/-- **No request is refused** by a heap that has what the network needs. -/
private theorem never_refused {heap : fictionet_net.iface.heap.Heap H fictionet_block.region.Borrowed} {left : H → Nat}
    (keeps : Keeps heap log) (lends : Lends heap left) (capable : driver.capabilities dev = ok caps)
    (b : Builder A acquire) (limits : NetLimits) (h : H) (now : fictionet_core.Time) {needed : Nat} (needs : Needs limits needed)
    (has : needed ≤ left h) (h' dev') :
    fictionet_net.net.builder.Builder.build_on driver heap (noHeap Unit) b limits none h ((), (), ()) dev now ≠ ok (.Err .Allocation, h', dev') := by
  intro refused
  rcases NetCalls.build_cases keeps (noHeap_grows Unit) ((), (), ()) capable b limits now h with ⟨_, run⟩ | ⟨_, ⟨_, run⟩ | ⟨_, run⟩ |
    ⟨_, _, _, is, _, ⟨⟨_, short⟩, _⟩ | ⟨_, _, _, _, _, _, _, ⟨_, run⟩ | ⟨_, _, run, _⟩⟩⟩⟩
  case inr.inr.inr.inl =>
    have less := (short left lends).trans_eq (needs.cost is)
    exact absurd has (by exact_mod_cast less.not_ge)
  all_goals cases Library.ok_inj (run.symm.trans refused)

/-- **A new network is as asked**: each call on the settings changes its own and no other; `Builder::build` always
answers, with the device as it was, and gives a network or the error of the first thing that does not allow one; when
the heap refuses a request, all it gave goes back; and the network stands on new memory and is a start of the
whole-stack statement, on the settings asked for, at the caller's time. `Limits::memory_bytes` octets are enough for
`Builder::build_in`, which then does the same, and fewer are refused. -/
theorem new_network_is_as_asked : NewNetworkIsAsAsked where
  settings := settings_kept
  build driver heap log keeps later grows b h g dev caps capable now := by
    rw [show native.build driver heap later b h g dev now = _ from build_from_eq]
    exact builds keeps grows capable b _ h g now
  sizes := limits_sizes
  size := memory_bytes_iff
  buildIn driver heap log left keeps lends b octets h dev caps has capable now := by
    obtain ⟨sized, told, sizes⟩ := limits_sizes b.memory
    obtain ⟨no, suits⟩ := NetCalls.build_sized (heap := heap) (later := noHeap _) (g := ((), (), ())) capable b b.memory now h octets told
    refine ⟨sized, told, fun refused => no fun suits => refused ((serves_iff _ _).mp suits), fun serves => ?_⟩
    have ran := suits ((serves_iff _ _).mpr serves)
    cases sized with
    | Err why => exact ran
    | Ok needed =>
      by_cases few : octets < needed
      · exact (ite_eq_left few).mpr (ran.trans (ite_eq_left few))
      refine (ite_eq_right few).mpr ?_
      have same := ran.trans (ite_eq_right few)
      exact ⟨(congrArg _ same).mpr (builds keeps (noHeap_grows _) capable b b.memory h ((), (), ()) now), fun h' dev' refused =>
        never_refused keeps lends capable b b.memory h now sizes.2.2 (by scalar_tac) h' dev' (same.symm.trans refused)⟩

/-- **A network the builder makes has the places `PublicNetStart` asks for** (`waiting`): those for ICMP
messages that the limits ask for, of which the builder refuses fewer than four, and four for Time Exceeded. -/
theorem Builds.waiting {b : Builder A acquire} {limits : NetLimits} {h h' : H} {g : G × G × G} {grows : Grows later} {now : fictionet_core.Time} {net dev'}
    (made : Builds driver grows log b limits caps h g dev now (ok (.Ok net, h', dev'))) :
    ∃ start : PublicNetStart (heapOf acquire driver grows) (stateOf (p := heapOf acquire driver grows) net dev'),
      (_root_.Link.Calls.placesOf (heapOf acquire driver grows).ip.messagesRef start.ipArenas.messages).length =
        messagesFor limits ∧ 4 ≤ limits.icmp_messages.val := by
  obtain ⟨_, _, _, run, _, answers, network⟩ := made
  cases Library.ok_inj run
  obtain ⟨_, ⟨_, _, _, _, _, four⟩, _⟩ := answers
  obtain ⟨_, _, _, _, newIp, _, _, start, asked⟩ := network net rfl
  exact ⟨start, asked.ipArenas ▸ newIp.waiting grows, four⟩

end NetAccept
