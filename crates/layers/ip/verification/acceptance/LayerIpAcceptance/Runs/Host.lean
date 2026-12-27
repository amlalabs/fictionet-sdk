import IpLayer.Top.Form.Rfc

/-! The state the RFC rules of the running IP host read, and the host one step sees: its static
route, chosen for the address that step is about, and the address it only takes in.

Which of several equally long routes is used is the host's choice (`RoutePick`; RFC 1812 5.2.4.3
leaves it open), and so is taking in addresses the host does not hold (`any_ip`). -/

open Aeneas Aeneas.Std
open fictionet_core fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerSend IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
set_option autoImplicit false

namespace IpLayerAcceptance.Runs

/-- `IpEvolvedState` with the time IP knows and the time each owed message's next hop was found.
* `clock`: the latest clock a call gave IP (`Host.now` once every call that brings a clock stores it).
  `ClockMoved` sets it, in every event that has a time.
* `picked`: for each message of `q.owed`, in its order, the clock at which its next hop was last
  found. Set when the message is owed (`Owes`), and again by a configure, an `any_ip` call and a
  link report (`Rechecked`) and by a Redirect for its path (`RedirectMoves`). `none`: a later
  Redirect took the place of the one the message goes by, and its path has had no first hop
  since, so it keeps the gateway it had.
* `errors4`: the clocks at which an ICMP error for a datagram handed back was owed (`HandedBack`), as `q.errors6` has them
  for ICMPv6. -/
structure IpHost extends IpEvolvedState where
  clock : Nat
  errors4 : List Nat
  picked : List (Option Nat)

/-- RFC 1812 5.2.4.3 leaves open which of several longest routes a host uses. A host uses one, the
same for the same routes, clock and destination. -/
structure RoutePick where
  route4 : List StaticRoute4 → Nat → BitVec 32 → Option (BitVec 32)
  longest4 : ∀ routes now destination, LongestPrefixRoute4 routes destination now (route4 routes now destination)
  route6 : List StaticRoute6 → Nat → BitVec 128 → Option (BitVec 128)
  longest6 : ∀ routes now destination, LongestPrefixRoute6 routes destination now (route6 routes now destination)

/-- Among finitely many things with a property, one has the greatest size. -/
theorem exists_longest {α : Type} (size : α → Nat) (P : α → Prop) (rows : List α) :
    (∀ r ∈ rows, ¬ P r) ∨ ∃ r ∈ rows, P r ∧ ∀ r' ∈ rows, P r' → size r' ≤ size r := by
  induction rows with
  | nil => exact .inl (fun _ h => by cases h)
  | cons r rows ih =>
    by_cases hr : P r
    · refine .inr ?_
      rcases ih with none_ | ⟨best, mem, holds, most⟩
      · refine ⟨r, List.mem_cons_self .., hr, fun r' h' p' => ?_⟩
        rcases List.mem_cons.mp h' with rfl | h'
        · exact Nat.le_refl _
        · exact absurd p' (none_ r' h')
      · by_cases le : size r ≤ size best
        · refine ⟨best, List.mem_cons_of_mem _ mem, holds, fun r' h' p' => ?_⟩
          rcases List.mem_cons.mp h' with rfl | h'
          · exact le
          · exact most r' h' p'
        · refine ⟨r, List.mem_cons_self .., hr, fun r' h' p' => ?_⟩
          rcases List.mem_cons.mp h' with rfl | h'
          · exact Nat.le_refl _
          · exact Nat.le_trans (most r' h' p') (Nat.le_of_lt (Nat.lt_of_not_le le))
    · rcases ih with none_ | ⟨best, mem, holds, most⟩
      · refine .inl fun r' h' => ?_
        rcases List.mem_cons.mp h' with rfl | h'
        · exact hr
        · exact none_ r' h'
      · refine .inr ⟨best, List.mem_cons_of_mem _ mem, holds, fun r' h' p' => ?_⟩
        rcases List.mem_cons.mp h' with rfl | h'
        · exact absurd p' hr
        · exact most r' h' p'

theorem longestPrefixRoute4_exists (rows : List StaticRoute4) (d : BitVec 32) (now : Nat) :
    ∃ gw, LongestPrefixRoute4 rows d now gw := by
  rcases exists_longest (·.prefixLen) (routeMatches4 now d) rows with none_ | ⟨r, mem, holds, most⟩
  · exact ⟨none, none_⟩
  · exact ⟨some r.gateway, r, mem, holds, rfl, most⟩

theorem longestPrefixRoute6_exists (rows : List StaticRoute6) (d : BitVec 128) (now : Nat) :
    ∃ gw, LongestPrefixRoute6 rows d now gw := by
  rcases exists_longest (·.prefixLen) (routeMatches6 now d) rows with none_ | ⟨r, mem, holds, most⟩
  · exact ⟨none, none_⟩
  · exact ⟨some r.gateway, r, mem, holds, rfl, most⟩

/-- There is such a choice: the rules below are about some host. -/
theorem routePick_exists : Nonempty RoutePick :=
  ⟨{ route4 := fun rows now d => (longestPrefixRoute4_exists rows d now).choose
     longest4 := fun rows now d => (longestPrefixRoute4_exists rows d now).choose_spec
     route6 := fun rows now d => (longestPrefixRoute6_exists rows d now).choose
     longest6 := fun rows now d => (longestPrefixRoute6_exists rows d now).choose_spec }⟩

/-- The path of an answer to the IPv4 datagram `p`: from the address it came to, to its source. -/
def answerPath4 (p : List UInt8) : PathKey := ⟨false, destination4 p, source4 p, v4Tos p⟩
/-- The path of an answer to the IPv6 packet `p`. -/
def answerPath6 (p : List UInt8) : PathKey := ⟨true, destination6 p, source6 p, trafficClass6 p⟩
/-- The path of an answer about the reassembly `k`. -/
def answerPathKey : Key → PathKey
  | .v4 s d _ _ => ⟨false, d, s, 0⟩
  | .v6 s d _ => ⟨true, d, s, 0⟩
/-- The path of a SEND whose octets are not written. -/
def requestPath (req : SendRequest) : PathKey := ⟨req.ipv6, req.source, req.destination, req.tos⟩

/-- The path whose first hop the event asks for, or none when it asks for none: a SEND's own path;
for a datagram that arrives, is completed or is handed back, the path of an answer to it; the path
a transport names. (An owed message has its next hop already: `Leaves`; an IPv4 reassembly's end is `ReassemblyEnds4`.) -/
def _root_.FictionetSpec.Ip.Host.Whole.Ev.path : Whole.Ev → Option PathKey
  | .recv4 p .. | .icmp4 _ p .. | .handBack4 _ p .. | .frag4 _ p .. | .discardOverlap4 _ p ..
  | .completeReasm4 _ p .. | .completeReasmIcmp4 _ _ p .. => some (answerPath4 p)
  | .recv6 p .. | .reject6 _ p .. | .icmp6 _ p .. | .handBack6 _ p .. | .frag6 _ p ..
  | .completeReasm6 _ p .. | .completeReasmIcmp6 _ _ p .. | .completeReasmFrag6 _ _ p .. | .completeReasmReject6 _ _ p .. =>
      some (answerPath6 p)
  | .expireReasm6 _ k _ | .dropReasm4 k | .dropReasm6 k => some (answerPathKey k)
  | .send4 _ _ req .. | .send6 _ req .. => some (sendKey req)
  | .send4Unsent _ _ req .. | .send4Refused _ _ req _ | .send6Unsent _ req .. | .send6Refused req _ =>
      some (requestPath req)
  | .advice _ k | .raise _ k _ | .forget _ k | .maxSizes k .. => some k
  | _ => none

/-- The router of the static route the host uses at `t` to `destination` (RFC 1812 5.2.4.3, RFC 4632 5.1). -/
def IpHost.router4 (pick : RoutePick) (st : IpHost) (t : Nat) (destination : List UInt8) :
    Option (BitVec 32) :=
  pick.route4 (st.tried4.map toSpecRoute4) t (addr4 destination)
def IpHost.router6 (pick : RoutePick) (st : IpHost) (t : Nat) (destination : List UInt8) :
    Option (BitVec 128) :=
  pick.route6 (st.tried6.map toSpecRoute6) t (addr6 destination)

/-- The host at `t` for the path `k`: the router of the static route to `k`'s destination takes the
place of the default router. With it, `FirstHop` reads: on the link; else the Redirect of the path;
else the static route; else the default router (RFC 1122 3.3.1.1, 3.3.1.2). -/
def IpHost.hostRouting (c₀ : Config) (pick : RoutePick) (st : IpHost) (t : Nat) (k : PathKey) :
    HostConfig :=
  hostConfigWithStatic (st.hostConfig c₀)
    (if k.ipv6 then none else (st.router4 pick t k.destination).map (⟨·⟩))
    (if k.ipv6 then (st.router6 pick t k.destination).map (⟨·⟩) else none)

/-- The rule holds what `.routedWrap4` asks: the router is the longest-prefix route's to `k`'s own destination. -/
theorem router4_longest (pick : RoutePick) (st : IpHost) (t : Nat) (d : List UInt8) :
    LongestPrefixRoute4 (st.routes4.map toSpecRoute4) (addr4 d) t (st.router4 pick t d) := by
  simpa [IpHost.router4, LongestPrefixRoute4, mem_triedOrder] using pick.longest4 (st.tried4.map toSpecRoute4) t (addr4 d)
theorem router6_longest (pick : RoutePick) (st : IpHost) (t : Nat) (d : List UInt8) :
    LongestPrefixRoute6 (st.routes6.map toSpecRoute6) (addr6 d) t (st.router6 pick t d) := by
  simpa [IpHost.router6, LongestPrefixRoute6, mem_triedOrder] using pick.longest6 (st.tried6.map toSpecRoute6) t (addr6 d)

/-- With no static route it is the host's own configuration. -/
theorem hostRouting_no_routes {c₀ : Config} {pick : RoutePick} {st : IpHost} {t : Nat} {k : PathKey}
    (none4 : st.routes4 = []) (none6 : st.routes6 = []) : st.hostRouting c₀ pick t k = st.hostConfig c₀ := by
  have r4 : st.router4 pick t k.destination = none := by
    have h := router4_longest pick st t k.destination
    rw [none4] at h
    cases is : st.router4 pick t k.destination with
    | none => rfl
    | some gw => rw [is] at h; obtain ⟨_, mem, _⟩ := h; cases mem
  have r6 : st.router6 pick t k.destination = none := by
    have h := router6_longest pick st t k.destination
    rw [none6] at h
    cases is : st.router6 pick t k.destination with
    | none => rfl
    | some gw => rw [is] at h; obtain ⟨_, mem, _⟩ := h; cases mem
  unfold IpHost.hostRouting
  rw [r4, r6]
  simp [hostConfigWithStatic]

/-- The host takes the IPv4 address `a` in at `t` and does not hold it: `any_ip` accepts it
(`AnyIpAccepts4`) by the route the host uses to it. A directed broadcast address of the host's
networks is not one: it "MUST NOT be used as a source address" (RFC 1122 3.2.1.3 (d)), and a
datagram to it comes as a broadcast. -/
def IpHost.TakesIn4 (c₀ : Config) (pick : RoutePick) (st : IpHost) (t : Nat) (a : List UInt8) : Prop :=
  a.length = 4 ∧ (st.hostConfig c₀).local4 a = false ∧ (st.hostConfig c₀).broadcast4 a = false ∧
  AnyIpAccepts4 st.anyIp (st.addrs4.map (·.address.bv)) (st.routes4.map toSpecRoute4) (addr4 a) t false true ∧
  ∃ gw, st.router4 pick t a = some gw ∧ gw ∈ st.addrs4.map (·.address.bv)

/-- The host takes the IPv6 address `a` in at `t` and does not hold it (`AnyIpAccepts6`). -/
def IpHost.TakesIn6 (c₀ : Config) (pick : RoutePick) (st : IpHost) (t : Nat) (a : List UInt8) : Prop :=
  a.length = 16 ∧ (st.hostConfig c₀).own6 a = false ∧
  AnyIpAccepts6 st.anyIp (st.q.six.held.map fun held => addr6 held.1) (st.routes6.map toSpecRoute6) (addr6 a) t true ∧
  ∃ gw, st.router6 pick t a = some gw ∧ gw ∈ st.q.six.held.map fun held => addr6 held.1

open Classical in
/-- What a step on the path `k` counts at `t`: the path's own source, when the host only takes it in.
`connected`: the destination is that address itself or on one of the host's networks (RFC 1122
3.3.1.1). -/
noncomputable def IpHost.takenOn (c₀ : Config) (pick : RoutePick) (st : IpHost) (t : Nat) (k : PathKey) :
    TakenAddress :=
  if k.ipv6 then { v6 := if st.TakesIn6 c₀ pick t k.source then some ⟨addr6 k.source⟩ else none }
  else if st.TakesIn4 c₀ pick t k.source then
    { v4 := some ⟨addr4 k.source⟩
      connected := decide (k.destination = k.source) || (st.hostConfig c₀).onNet4 k.destination }
  else {}

/-- The host at `t` for the path `k`: its static route (`hostRouting`) and its source (`takenOn`). -/
noncomputable def IpHost.hostOn (c₀ : Config) (pick : RoutePick) (st : IpHost) (t : Nat) (k : PathKey) :
    HostConfig :=
  hostConfigTaking (st.hostRouting c₀ pick t k) (st.takenOn c₀ pick t k)

/-- The first hops of the path `k` at `t`: `rfc/ip`'s, for that host. -/
def IpHost.FirstHopAt (c₀ : Config) (pick : RoutePick) (st : IpHost) (t : Nat) (k : PathKey)
    (hop : List UInt8) : Prop :=
  FirstHop (st.hostOn c₀ pick t k) st.q.paths k hop

/-- The IPv4 datagram an event is about, one that came in or was handed back: those whose path is `answerPath4`. -/
def _root_.FictionetSpec.Ip.Host.Whole.Ev.datagram4 : Whole.Ev → Option (List UInt8)
  | .recv4 p .. | .icmp4 _ p .. | .handBack4 _ p .. | .frag4 _ p .. | .discardOverlap4 _ p ..
  | .completeReasm4 _ p .. | .completeReasmIcmp4 _ _ p .. => some p
  | _ => none

/-- The event is about an IPv4 datagram whose source is an address the host holds, and the host refuses those
(`rejectOwnSource4`: `loopback` is off). An address only taken in does not count here. -/
def IpHost.refusesSource4 (c₀ : Config) (st : IpHost) (ev : Whole.Ev) : Bool :=
  ev.datagram4.any fun p => (st.hostConfig c₀).rejectOwnSource4 && (st.hostConfig c₀).local4 (source4 p)

/-- What a hand-back of the IPv6 packet `p` counts: its destination, taken in when it came, also when its route has ended
since. The error then goes from an address the host holds: "a unicast address that does not belong to the node ... the
Source Address of the ICMPv6 packet MUST be a unicast address belonging to the node" (RFC 4443 2.2 (b)). Not a group, `::` or
the loopback address, which no host holds or takes in (RFC 4291 2.5.2, 2.5.3). -/
def IpHost.handedBack6 (c₀ : Config) (st : IpHost) (p : List UInt8) : TakenAddress :=
  if (st.hostConfig c₀).own6 (destination6 p) || (destination6 p).head? == some 255 || (addr6 (destination6 p)).toNat ≤ 1 then {}
  else { v6 := some ⟨addr6 (destination6 p)⟩ }

open Classical in
/-- The host at `t` for the event `ev` on the path `k`: `hostOn`, but the end of an IPv6 reassembly counts nothing, so
that its error goes from an address held also when the destination is only taken in (RFC 4443 2.2 (b)); and nothing is taken in for a datagram whose
source the host refuses, so `Addressed4` refuses it (`Taking.source` of the form before). A SEND is no such event. -/
noncomputable def IpHost.hostFor (c₀ : Config) (pick : RoutePick) (st : IpHost) (t : Nat) (ev : Whole.Ev)
    (k : PathKey) : HostConfig :=
  match ev with
  | .expireReasm6 .. => st.hostRouting c₀ pick t k
  | .handBack6 _ p .. => hostConfigTaking (st.hostRouting c₀ pick t k) (st.handedBack6 c₀ p)
  | _ => if st.refusesSource4 c₀ ev then st.hostRouting c₀ pick t k else st.hostOn c₀ pick t k

/-- The addresses the host may send from at `t` (RFC 1122 3.2.1.3: "the IP source address MUST be
one of its own IP addresses"; RFC 4862 5.4). -/
def IpHost.SendsFrom4 (c₀ : Config) (pick : RoutePick) (st : IpHost) (t : Nat) (a : List UInt8) : Prop :=
  (st.hostConfig c₀).local4 a = true ∨ st.TakesIn4 c₀ pick t a
def IpHost.SendsFrom6 (c₀ : Config) (pick : RoutePick) (st : IpHost) (t : Nat) (a : List UInt8) : Prop :=
  (st.hostConfig c₀).own6 a = true ∨ st.TakesIn6 c₀ pick t a

/-- With `any_ip` off a step counts nothing. -/
theorem takenOn_off {c₀ : Config} {pick : RoutePick} {st : IpHost} {t : Nat} {k : PathKey}
    (off : st.anyIp = false) : st.takenOn c₀ pick t k = {} := by
  have no4 (a) : ¬ st.TakesIn4 c₀ pick t a := fun ⟨_, _, _, h, _⟩ => by simpa [off] using (h.1 rfl).1
  have no6 (a) : ¬ st.TakesIn6 c₀ pick t a := fun ⟨_, _, h, _⟩ => by simpa [off] using (h.1 rfl).1
  unfold IpHost.takenOn
  simp [no4, no6]

/- RFC text (verbatim):
RFC 8200 5:
  A node must be able to accept a fragmented packet that, after
  reassembly, is as large as 1500 octets.
RFC 8201 5.4:
  A packetization layer (e.g., TCP) must use the PMTU for the path(s)
  in use by a connection
RFC 8201 5.4:
  The value sent in the TCP MSS option is independent of the PMTU; it
  is determined by the receiver reassembly limit EMTU_R.
-/
/-- The sizes a transport is told for an IPv6 destination, after the 40-octet header: `mmsR` from what
the host reassembles or takes whole, `mmsS` from the smaller of the link's MTU and the path's estimate.
Either is at most 65535, the most a 16-bit Payload Length counts (RFC 8200 3); a link shorter than
the header leaves nothing. -/
def Sizes6 (c₀ : Config) (st : IpHost) (destination : List UInt8) (mmsR mmsS : Nat) : Prop :=
  let cfg := st.q.cfg6 (st.hostConfig c₀)
  mmsR = min 65535 (max (st.q.reassembly_data4.getD 0) (cfg.mtu6 - 40)) ∧
    mmsS = min 65535 (min cfg.mtu6 (st.q.paths.sendLimit cfg ⟨true, [], destination, 0⟩) - 40)

end IpLayerAcceptance.Runs
