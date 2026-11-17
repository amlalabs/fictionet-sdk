import LinkEngineSpec

/-! The specified output queue grows on every targeted ARP request, even
when the caller never drains it. This is a property of the specification,
independent of any Rust representation. -/

namespace LinkCapacity

open LinkEngineSpec

def incoming : ArpPacket :=
  { hrd := 1, pro := 0x0800, op := 1,
    sha := Link.Examples.yMac.toList, spa := Link.Examples.yIp,
    tha := Link.Examples.xMac.toList, tpa := Link.Examples.xIp }

theorem incoming_valid : Link.Arp.WellFormed incoming ∧
    Link.Arp.isEthernetIPv4 incoming = true ∧ incoming.op = 1 ∧
    Examples.config.ipv4.contains incoming.tpa = true := by
  simp [Link.Arp.WellFormed, Link.Arp.isEthernetIPv4, Link.Arp.hrdEthernet,
    Link.Eth.etherTypeIPv4, incoming, Examples.config,
    Link.Examples.xMac, Link.Examples.yMac, Link.Examples.xIp, Link.Examples.yIp]

def response : Output :=
  .arp incoming.sha
    { incoming with
      op := 2
      sha := Examples.config.mac.toList
      spa := incoming.tpa
      tha := incoming.sha
      tpa := incoming.spa }

theorem receive_response (s : State) (hc : s.config = Examples.config)
    (hp : s.arpPending = []) :
    (receiveArp s incoming).config = Examples.config ∧
    (receiveArp s incoming).arpPending = [] ∧
    (receiveArp s incoming).out = s.out ++ [response] := by
  simp [receiveArp, incoming, hc, hp, Examples.config,
    Link.Examples.xMac, Link.Examples.yMac, Link.Examples.xIp,
    Link.Examples.yIp, emit, response]

def requests : Nat → State
  | 0 => Examples.start
  | n + 1 => receiveArp (requests n) incoming

theorem requests_shape (n : Nat) :
    (requests n).config = Examples.config ∧
    (requests n).arpPending = [] ∧
    (requests n).out.length = Examples.start.out.length + n := by
  induction n with
  | zero => exact ⟨rfl, rfl, by simp [requests]⟩
  | succ n ih =>
    obtain ⟨hc, hp, ho⟩ := receive_response (requests n) ih.1 ih.2.1
    exact ⟨hc, hp, by simp [requests, ho, ih.2.2, Nat.add_assoc]⟩

theorem run_append {s t u : State} {xs ys : List Action} {os ps : List (Option Output)}
    (first : Run s xs os t) (second : Run t ys ps u) :
    Run s (xs ++ ys) (os ++ ps) u := by
  induction first with
  | nil => exact second
  | cons head tail ih => exact .cons head (ih second)

theorem requests_run (n : Nat) :
    Run Examples.start (List.replicate n (.arp incoming))
      (List.replicate n none) (requests n) := by
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    rw [List.replicate_succ', List.replicate_succ']
    have last : Run (requests n) [.arp incoming] [none] (requests (n + 1)) :=
      .cons ⟨Examples.choices, rfl⟩ (.nil _)
    exact run_append ih last

theorem output_exceeds_every_bound (bound : Nat) :
    ∃ s actions observations, Initial Examples.start ∧
      Run Examples.start actions observations s ∧ bound < s.out.length := by
  refine ⟨requests (bound + 1), _, _, ?_, requests_run (bound + 1), ?_⟩
  · exact ⟨Examples.config, Examples.choices, by
      simp [Config.Valid, Examples.config, Link.Examples.xMac, Link.Examples.xIp], rfl⟩
  · have h := (requests_shape (bound + 1)).2.2
    omega

#print axioms output_exceeds_every_bound

def implementationRequests {σ : Type} (impl : Interface.Engine σ) : Nat → σ
  | 0 => impl.start Examples.config Examples.choices
  | n + 1 => (impl.step (implementationRequests impl n) (.arp incoming) Examples.choices).2

theorem implementation_reachable {σ : Type} (impl : Interface.Engine σ) (n : Nat) :
    impl.Reachable Examples.config (implementationRequests impl n) := by
  induction n with
  | zero => exact .start Examples.choices
  | succ n ih => exact .step (.arp incoming) Examples.choices ih

/-- The exact start and step obligations force the same unbounded pending
output lengths in every implementation's view. -/
theorem no_uniform_output_bound {σ : Type} (impl : Interface.Engine σ)
    (hs : impl.view (impl.start Examples.config Examples.choices) = Examples.start)
    (ht : ∀ st a c, impl.Reachable Examples.config st →
      ((impl.step st a c).1, impl.view (impl.step st a c).2) = step (impl.view st) a c) :
    ¬ ∃ bound, ∀ st, impl.Reachable Examples.config st → (impl.view st).out.length ≤ bound := by
  have views : ∀ n, impl.view (implementationRequests impl n) = requests n := by
    intro n
    induction n with
    | zero => exact hs
    | succ n ih =>
      have h := congrArg Prod.snd
        (ht (implementationRequests impl n) (.arp incoming) Examples.choices
          (implementation_reachable impl n))
      simpa only [implementationRequests, ih, step, requests] using h
  rintro ⟨bound, hb⟩
  have h := hb (implementationRequests impl (bound + 1)) (implementation_reachable impl _)
  rw [views] at h
  have hn := (requests_shape (bound + 1)).2.2
  omega

#print axioms no_uniform_output_bound

/-- The complete interface obligation record is incompatible with a
uniform bound on pending outputs. This diagnoses the frozen interface;
it is not a memory theorem about an implementation. -/
theorem obligations_preclude_output_bound {σ : Type} (impl : Interface.Engine σ)
    (layer : Link.Nd.Ipv6Layer) (h : Interface.Obligations layer impl) :
    ¬ ∃ bound, ∀ st, impl.Reachable Examples.config st →
      (impl.view st).out.length ≤ bound := by
  have hv : Examples.config.Valid := by
    simp [Config.Valid, Examples.config, Link.Examples.xMac, Link.Examples.xIp]
  exact no_uniform_output_bound impl
    (h.start Examples.config Examples.choices hv)
    (fun st a c hr => h.refines Examples.config st a c hv hr)

#print axioms obligations_preclude_output_bound

/-! These storage checks do not discharge the output-queue conflict above.
They exercise the RFC-permitted limits independently of output admission. -/

namespace Tables

def config : Config := { Examples.config with
  routerCapacity := 2, prefixCapacity := 1, slaacCapacity := 1 }

def start : State := initial config Examples.choices

example : Initial start := ⟨config, Examples.choices, by
  simp [Config.Valid, config, Examples.config, Link.Examples.xMac, Link.Examples.xIp], rfl⟩

def first : PrefixInfo := { Examples.prefixInfo with autonomous := true }

def second : PrefixInfo := { first with
  prefixAddr := #v[0x20, 1, 0x0D, 0xB8, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }

def prefixFull : State := onLinkPrefix start first

/-- RFC 4861 section 5.3 permits prefix collection under storage pressure.
The new prefix is retained; no unbounded append or address deletion occurs. -/
example : prefixFull.prefixes.length = 1 ∧
    (onLinkPrefix prefixFull second).prefixes =
      [{ address := second.prefixAddr, length := 64, expires := some 60000 }] ∧
    (onLinkPrefix prefixFull second).addresses = start.addresses := by decide

example : (onLinkPrefix prefixFull { first with onLink := false }).prefixes =
    prefixFull.prefixes := by decide

/-- Refreshing an existing prefix at capacity is accepted without discarding
it; the zero lifetime still withdraws it (RFC 4861 section 6.3.4). -/
example : (onLinkPrefix prefixFull { first with validLifetime := .seconds 120 }).prefixes =
      [{ address := first.prefixAddr, length := 64, expires := some 120000 }] ∧
    (onLinkPrefix prefixFull { first with validLifetime := .seconds 0 }).prefixes = [] := by decide

theorem prefix_bound (s : State) (p : PrefixInfo)
    (before : s.prefixes.length ≤ s.config.prefixCapacity) :
    (onLinkPrefix s p).prefixes.length ≤ s.config.prefixCapacity := by
  unfold onLinkPrefix
  split
  · exact before
  · dsimp only
    split
    · simp only [List.length_drop, List.length_append, List.length_cons, List.length_nil]
      omega
    · exact (List.length_filter_le _ _).trans before

def globalFull : State := autonomousPrefix start first false false Examples.choices

/-- RFC 8981 section 4's creation limit admits the first global address and
rejects further creation while preserving link-local and existing addresses. -/
example : globalFull.addresses.length = 2 ∧
    autonomousPrefix globalFull second false false Examples.choices = globalFull := by decide

/-- RFC 4862 section 5.5.3 updates remain mandatory when creation is full. -/
example : (autonomousPrefix globalFull { first with validLifetime := .seconds 120 }
    false false Examples.choices).addresses.any
      (fun a => a.address == makeAddress start first.prefixAddr && a.validUntil == some 120000)
      = true := by decide

def withManual : State := { start with addresses := start.addresses ++
  [{ address := makeAddress start second.prefixAddr, status := .preferred }] }

example : (autonomousPrefix withManual first false false Examples.choices).addresses.length = 3 ∧
    (autonomousPrefix withManual first false false Examples.choices).addresses.any
      (fun a => a.address == makeAddress start second.prefixAddr && !a.autoconfigured) = true := by decide

def routerTwo : Ip6 := #v[0xFE, 0x80, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
def routerThree : Ip6 := #v[0xFE, 0x80, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4]
def routersFull : State := { start with routers :=
  [{ address := Examples.peer, expires := 60000 }, { address := routerTwo, expires := 60000 }] }
def advertisement : NdMessage := ⟨.ra none false false 120 none none, []⟩
def routerIp (source : Ip6) : IpFields := ⟨source, Link.Nd.allNodes, 255, [], 0, none⟩

example : (receiveRa start (routerIp routerThree) advertisement none false false 120
    none none false Examples.choices).routers =
    [{ address := routerThree, expires := 120000 }] := by decide

/-- At least two default routers are retained. A full list may refuse a new
router but still refreshes a retained router (RFC 4861 sections 5.3 and 6.3.4). -/
example : (receiveRa routersFull (routerIp routerThree) advertisement none false false 120
    none none false Examples.choices).routers = routersFull.routers ∧
    (receiveRa routersFull (routerIp Examples.peer) advertisement none false false 120
      none none false Examples.choices).routers =
      [{ address := Examples.peer, expires := 120000 }, { address := routerTwo, expires := 60000 }] := by decide

def firstRa : NdMessage := { advertisement with options := [.prefixInfo first] }
def secondRa : NdMessage := { advertisement with options := [.prefixInfo second] }
def afterFirst : State := receiveNd start (routerIp Examples.peer) firstRa false Examples.choices
def afterSecond : State := receiveNd afterFirst (routerIp routerTwo) secondRa false Examples.choices
def afterThird : State := receiveNd afterSecond (routerIp routerThree) advertisement false Examples.choices

/-- A finite input schedule fills the global-address and prefix budgets,
then the router budget. Further advertisements preserve admitted addresses
while the permitted prefix replacement and router refusal take effect. -/
example : Run start
    [.nd (routerIp Examples.peer) firstRa false, .nd (routerIp routerTwo) secondRa false,
     .nd (routerIp routerThree) advertisement false]
    [none, none, none] afterThird :=
  .cons ⟨Examples.choices, rfl⟩
    (.cons ⟨Examples.choices, rfl⟩ (.cons ⟨Examples.choices, rfl⟩ (.nil _)))

example : afterThird.routers.length = 2 ∧ afterThird.prefixes.length = 1 ∧
    afterThird.addresses.length = 2 ∧
    afterThird.addresses.any (fun a => a.address == makeAddress start first.prefixAddr) = true := by decide

/-- The former unbounded append outcomes are rejected in this execution. -/
example : (step afterFirst (.nd (routerIp routerTwo) secondRa false) Examples.choices).2.addresses.length ≠ 3 ∧
    (step afterSecond (.nd (routerIp routerThree) advertisement false) Examples.choices).2.routers.length ≠ 3 := by decide

def formerAddressAppend : State := { afterSecond with addresses := afterSecond.addresses ++
  [{ address := makeAddress start second.prefixAddr, autoconfigured := true, prefixLength := 64 }] }

example : ¬ Run afterFirst [.nd (routerIp routerTwo) secondRa false] [none] formerAddressAppend := by
  intro run
  cases run with
  | cons head tail =>
    cases tail
    obtain ⟨c, h⟩ := head
    have fixed : step afterFirst (.nd (routerIp routerTwo) secondRa false) c =
        (none, afterSecond) := by
      have room : ¬ afterFirst.routers.length ≥ afterFirst.config.routerCapacity := by decide
      have available : afterFirst.routers.length < afterFirst.config.routerCapacity := by decide
      have fresh : afterFirst.routers.any (fun r => r.address == routerTwo) = false := by decide
      have empty : afterFirst.neighbors = [] := by decide
      have full : (afterFirst.addresses.filter fun a => a.autoconfigured &&
          !Link.Nd.isLinkLocal a.address).length ≥ afterFirst.config.slaacCapacity := by decide
      have addresses (s : State) (p : PrefixInfo) : (onLinkPrefix s p).addresses = s.addresses := by
        unfold onLinkPrefix
        split <;> rfl
      have configuration (s : State) (p : PrefixInfo) : (onLinkPrefix s p).config = s.config := by
        unfold onLinkPrefix
        split <;> rfl
      simp [afterSecond, step, receiveNd, receiveRa, sourceMac, secondRa, advertisement,
        routerIp, room, available, fresh, neighbor, empty, raOption, autonomousPrefix, addresses,
        configuration, full]
    have length := congrArg (fun result => result.2.addresses.length) (fixed.symm.trans h)
    have good : afterSecond.addresses.length = 2 := by decide
    simp only [formerAddressAppend, List.length_append, List.length_cons, List.length_nil, good] at length
    omega

end Tables

#print axioms Tables.prefix_bound

end LinkCapacity
