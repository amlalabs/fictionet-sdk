import StackProofs.Top.Glue.PollEntryIpTaken
import StackProofs.Top.Glue.PollNativeIpv4RouteOrderSpec
import IpLayer.Lemmas.Host.TakenSource4

/-! When an IPv4 reassembly that ends by its timeout owes a Time Exceeded (RFC 1122 3.3.2),
and what that error is when the host does not hold the destination but takes it in under
`any_ip`. What the host takes in is read from its state at the clock of the end: no event
chooses it. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip
open IpLayerWire IpLayerHost
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace StackGlue.Poll

variable {c₀ : Config} {st : IpEvolvedState}

/-- The host holds the IPv4 address `address`. -/
def IpEvolvedState.holds4 (st : IpEvolvedState) (address : U32) : Bool :=
  st.addrs4.any fun cidr => decide (cidr.address = address)

/-- What the host takes in at `at_` for the IPv4 datagram `p`: the destination, when its routes
give it to the host, the host does not hold it, it is no broadcast address of the host's
networks, and the source is none of the host's own unless the host talks to itself. -/
def IpEvolvedState.takenFor4 (st : IpEvolvedState) (at_ : U64) (p : List UInt8) : TakenAddress :=
  if !bcastHop4 st.addrs4 (wireDestination4 p) && (st.q.loopback || !st.holds4 (wireSource4 p)) then
    if st.takes4 at_ (wireDestination4 p) && !st.holds4 (wireDestination4 p) then
      { v4 := some (wireDestination4 p)
        connected := takenDirect4 st.addrs4 (wireDestination4 p) (wireSource4 p) }
    else {}
  else {}

/-- `owe` is a valid Time Exceeded about the first fragment `z` from the host with `address`
among its own, to its first hop by the static router `router`. -/
def TakenExpire4ReplyOk (c₀ : Config) (cfg : HostConfig) (paths : HostPaths) (address : TakenAddress)
    (router : Option U32) (z : Zero) (owe : List StackBoundary.Frame) : Prop :=
  let wide := hostConfigTaking (hostConfigWithStatic cfg router none) address
  owe ≠ [] ∧ ¬ zeroNoErrorAbout4 z ∧ ∃ out x,
    Icmp4ErrorResponse (errorContext4 wide wide.upper4)
      ⟨z.invoking, if z.linkGroup then .broadcast else .unicast, broadcastTo4 wide (destination4 z.header)⟩
      .reassemblyTimeout out x ∧
    Carries4Reply (min wide.mtu4 (paths.sendLimit wide (key4Datagram out))) out owe ∧
    ∀ f ∈ owe, f.bytes.length ≤ c₀.mtu.val ∧ f.tos = 0 ∧ FirstHop wide paths (key4 f.bytes) f.nextHop

/-- Why an end at `now` with the first fragment `z` in hand and room for an error brings none:
the error is longer than the MTU, the source is an address the host itself holds, or there is
no valid error. For a destination the host takes in at `now` that is judged with the address
among the host's own; one that it neither holds nor takes in is nobody's here. -/
def IpEvolvedState.QuietEnd4 (c₀ : Config) (st : IpEvolvedState) (now : Nat) (z : Zero) : Prop :=
  let cfg := st.hostConfig c₀
  Expire4NativeSilence c₀ z ∨
  (cfg.rejectOwnSource4 = true ∧ cfg.local4 (source4 z.invoking) = true) ∨
  (∃ at_ : U64, at_.val = now ∧ (st.takenFor4 at_ z.invoking).v4.isSome = true ∧
    ¬ ∃ fs, TakenExpire4ReplyOk c₀ cfg st.q.paths (st.takenFor4 at_ z.invoking)
      (selectRoute4 st.routes4 (wireSource4 z.invoking) at_) z fs) ∨
  ((∀ at_ : U64, at_.val = now → (st.takenFor4 at_ z.invoking).v4 = none) ∧
    (cfg.local4 (destination4 z.header) = false ∨
      ¬ ∃ fs, OrderedExpire4ReplyOk c₀ cfg st.routes4 st.routes6 st.q.paths now z fs))

/-- A timed event that ends a reassembly is an error about a destination the host takes in at
that clock: the event names that address, the router for the error, and the valid error.
Every other end is `.orderedExpire4`. -/
def IpEvolvedState.NamesEnd4 (c₀ : Config) (st : IpEvolvedState) (ev : Whole.Ev) (lookup : U64)
    (address : TakenAddress) (router : Option U32) : Prop :=
  match ev with
  | .expireReasm4 now k owe =>
      lookup.val = now ∧ ∃ r z, (k, r) ∈ st.q.reasm ∧ r.zero = some z ∧
        address = st.takenFor4 lookup z.invoking ∧ address.v4.isSome = true ∧
        router = selectRoute4 st.routes4 (wireSource4 z.invoking) lookup ∧
        TakenExpire4ReplyOk c₀ (st.hostConfig c₀) st.q.paths address router z owe
  | _ => True

/-- About a datagram that RFC 1122 3.2.2 allows no error for, the host owes none, whatever it
takes in. -/
theorem IpEvolvedState.QuietEnd4.of_suppressed {now : Nat} {z : Zero}
    (suppressed : Icmp4ErrorSuppressed false (fun a => (st.hostConfig c₀).broadcast4 (natBytes 4 a.toNat) = true)
      ⟨z.invoking, if z.linkGroup then .broadcast else .unicast,
        broadcastTo4 (st.hostConfig c₀) (destination4 z.header)⟩) : st.QuietEnd4 c₀ now z := by
  by_cases taken : ∃ at_ : U64, at_.val = now ∧ (st.takenFor4 at_ z.invoking).v4.isSome = true
  · obtain ⟨at_, isNow, taken⟩ := taken
    exact .inr (.inr (.inl ⟨at_, isNow, taken, fun ⟨_, _, _, _, _, response, _⟩ =>
      response.fields.not_suppressed suppressed⟩))
  · exact .inr (.inr (.inr ⟨fun at_ isNow => Option.not_isSome_iff_eq_none.mp fun some_ => taken ⟨at_, isNow, some_⟩,
      .inr fun ⟨_, _, _, _, _, response, _⟩ => response.fields.not_suppressed suppressed⟩))

/-- About an ICMP message Linux sends no error about, the host owes none, whatever it takes in. -/
theorem IpEvolvedState.QuietEnd4.of_noErrorAbout {now : Nat} {z : Zero} (none_ : zeroNoErrorAbout4 z) :
    st.QuietEnd4 c₀ now z := by
  by_cases taken : ∃ at_ : U64, at_.val = now ∧ (st.takenFor4 at_ z.invoking).v4.isSome = true
  · obtain ⟨at_, isNow, taken⟩ := taken
    exact .inr (.inr (.inl ⟨at_, isNow, taken, fun ⟨_, _, owed, _⟩ => owed none_⟩))
  · exact .inr (.inr (.inr ⟨fun at_ isNow => Option.not_isSome_iff_eq_none.mp fun some_ => taken ⟨at_, isNow, some_⟩,
      .inr fun ⟨_, _, owed, _⟩ => owed none_⟩))

/-- An event about a fragment names no end. -/
theorem IpEvolvedState.namesEnd4_of_other {ev : Whole.Ev} (other : ∀ now k owe, ev ≠ .expireReasm4 now k owe)
    (lookup : U64) (address : TakenAddress) (router : Option U32) : st.NamesEnd4 c₀ ev lookup address router := by
  cases ev with
  | expireReasm4 now k owe => exact absurd rfl (other now k owe)
  | _ => trivial

/-- Both read only the IPv4 part of the state and the host's configuration. -/
theorem IpEvolvedState.quietEnd4_congr {s1 s2 : IpEvolvedState} (cfg : s1.hostConfig c₀ = s2.hostConfig c₀)
    (anyIp : s1.anyIp = s2.anyIp) (addrs : s1.addrs4 = s2.addrs4) (rows4 : s1.routes4 = s2.routes4)
    (rows6 : s1.routes6 = s2.routes6) (paths : s1.q.paths = s2.q.paths) (now : Nat) (z : Zero) :
    s1.QuietEnd4 c₀ now z ↔ s2.QuietEnd4 c₀ now z := by
  have loop : s1.q.loopback = s2.q.loopback := Bool.not_inj (congrArg HostConfig.rejectOwnSource4 cfg)
  unfold IpEvolvedState.QuietEnd4 IpEvolvedState.takenFor4 IpEvolvedState.takes4 IpEvolvedState.holds4
  rw [cfg, loop, anyIp, addrs, rows4, rows6, paths]

theorem IpEvolvedState.namesEnd4_congr {s1 s2 : IpEvolvedState} (cfg : s1.hostConfig c₀ = s2.hostConfig c₀)
    (anyIp : s1.anyIp = s2.anyIp) (addrs : s1.addrs4 = s2.addrs4) (rows4 : s1.routes4 = s2.routes4)
    (reasm : s1.q.reasm = s2.q.reasm) (paths : s1.q.paths = s2.q.paths)
    (ev : Whole.Ev) (lookup : U64) (address : TakenAddress) (router : Option U32) :
    s1.NamesEnd4 c₀ ev lookup address router ↔ s2.NamesEnd4 c₀ ev lookup address router := by
  have loop : s1.q.loopback = s2.q.loopback := Bool.not_inj (congrArg HostConfig.rejectOwnSource4 cfg)
  unfold IpEvolvedState.NamesEnd4 IpEvolvedState.takenFor4 IpEvolvedState.takes4 IpEvolvedState.holds4
  rw [cfg, loop, anyIp, addrs, rows4, reasm, paths]

theorem IpEvolvedState.hostConfig_local4 (c₀ : Config) (st : IpEvolvedState) (address : U32) :
    (st.hostConfig c₀).local4 (natBytes 4 address.val) = st.holds4 address := by
  have names (cidr : Cidr4) : (natBytes 4 address.val == natBytes 4 cidr.address.val) = decide (cidr.address = address) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
    exact ⟨fun h => UScalar.eq_of_val_eq (natBytes4_inj _ _ (u32_lt _) (u32_lt _) h.symm), fun h => by rw [h]⟩
  show ((st.addrs4.map fun e => (e.address, e.«prefix»)).any fun e => natBytes 4 address.val == natBytes 4 e.1.val) = _
  rw [List.any_map]
  unfold IpEvolvedState.holds4
  congr 1
  funext cidr
  exact names cidr

/-- The state may count as its own what it takes in for a datagram it already has. -/
theorem IpEvolvedState.takenFor4_taking (at_ : U64) (p : List UInt8) :
    st.Taking c₀ at_ (st.takenFor4 at_ p) none := by
  refine ⟨fun d named => ?_, fun d named => ?_, fun _ _ no => by cases no⟩
  · unfold IpEvolvedState.takenFor4 at named
    split at named
    · split at named
      · rename_i both
        cases named
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at both
        exact ⟨both.1, by rw [IpEvolvedState.hostConfig_local4]; exact both.2⟩
      · cases named
    · cases named
  · unfold IpEvolvedState.takenFor4 at named
    split at named
    · split at named <;> cases named
    · cases named

/-- The router `selectRoute4` picks is that of a longest live route, for a list of any length. -/
theorem selectRoute4_longest (rows : List routes.Route4) (dst : U32) (now : U64) {router : U32}
    (chosen : selectRoute4 rows dst now = some router) :
    LongestPrefixRoute4 (rows.map toSpecRoute4) dst.bv now.val (some router.bv) := by
  have reads (r : routes.Route4) : route4MatchesAt now dst r = true ↔ routeMatches4 now.val dst.bv (toSpecRoute4 r) := by
    unfold route4MatchesAt routeMatches4 toSpecRoute4
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨⟨live, width⟩, named⟩, inside⟩
      exact ⟨live, width, fun zero => named (UScalar.eq_of_val_eq (congrArg BitVec.toNat zero)), inside⟩
    · rintro ⟨live, width, named, inside⟩
      exact ⟨⟨⟨live, width⟩, fun zero => named (congrArg UScalar.bv zero)⟩, inside⟩
  have walk : ∀ (rest seen : List routes.Route4) (best : Option (U8 × U32)),
      (best = none → ∀ r ∈ seen, route4MatchesAt now dst r = false) →
      (∀ p, best = some p → ∃ r ∈ seen, route4MatchesAt now dst r = true ∧ p = (r.prefix_len, r.gateway) ∧
        ∀ r' ∈ seen, route4MatchesAt now dst r' = true → r'.prefix_len.val ≤ r.prefix_len.val) →
      ∀ p, rest.foldl (selectRoute4Step now dst) best = some p →
        ∃ r ∈ seen ++ rest, route4MatchesAt now dst r = true ∧ p = (r.prefix_len, r.gateway) ∧
          ∀ r' ∈ seen ++ rest, route4MatchesAt now dst r' = true → r'.prefix_len.val ≤ r.prefix_len.val := by
    intro rest
    induction rest with
    | nil => intro seen best _ some_ p is; simpa using some_ p is
    | cons head rest ih =>
      intro seen best none_ some_ p is
      have := ih (seen ++ [head]) (selectRoute4Step now dst best head) ?_ ?_ p is
      · simpa using this
      · intro empty r inside
        unfold selectRoute4Step at empty
        cases live : route4MatchesAt now dst head with
        | true => rw [live] at empty; cases best with
          | none => cases empty
          | some b => obtain ⟨_, _⟩ := b; simp only [↓reduceIte] at empty; split at empty <;> cases empty
        | false =>
          rw [live] at empty; simp only [Bool.false_eq_true, ↓reduceIte] at empty
          rcases List.mem_append.mp inside with old | new
          · exact none_ empty r old
          · rw [List.mem_singleton.mp new]; exact live
      · intro b now_
        unfold selectRoute4Step at now_
        cases live : route4MatchesAt now dst head with
        | false =>
          rw [live] at now_; simp only [Bool.false_eq_true, ↓reduceIte] at now_
          obtain ⟨r, inside, matches_, shape, longest⟩ := some_ b now_
          refine ⟨r, List.mem_append_left _ inside, matches_, shape, fun r' inside' matches' => ?_⟩
          rcases List.mem_append.mp inside' with old | new
          · exact longest r' old matches'
          · rw [List.mem_singleton.mp new, live] at matches'; cases matches'
        | true =>
          rw [live] at now_
          have last : head ∈ seen ++ [head] := by simp
          cases best with
          | none =>
            simp only [↓reduceIte, Option.some.injEq] at now_
            refine ⟨head, last, live, now_.symm, fun r' inside' matches' => ?_⟩
            rcases List.mem_append.mp inside' with old | new
            · rw [none_ rfl r' old] at matches'; cases matches'
            · rw [List.mem_singleton.mp new]
          | some old_ =>
            obtain ⟨r, inside, matches_, shape, longest⟩ := some_ old_ rfl
            subst shape
            simp only [↓reduceIte] at now_
            split at now_
            · rename_i longer
              cases now_
              refine ⟨head, last, live, rfl, fun r' inside' matches' => ?_⟩
              rcases List.mem_append.mp inside' with old | new
              · exact (longest r' old matches').trans (Nat.le_of_lt longer)
              · rw [List.mem_singleton.mp new]
            · rename_i shorter
              cases now_
              refine ⟨r, List.mem_append_left _ inside, matches_, rfl, fun r' inside' matches' => ?_⟩
              rcases List.mem_append.mp inside' with old | new
              · exact longest r' old matches'
              · rw [List.mem_singleton.mp new]; exact Nat.le_of_not_lt shorter
  unfold selectRoute4 at chosen
  obtain ⟨p, found, is⟩ := Option.map_eq_some_iff.mp chosen
  obtain ⟨r, inside, matches_, shape, longest⟩ := walk rows [] none (fun _ _ no => by cases no) (fun _ no => by cases no) p found
  subst shape
  refine ⟨toSpecRoute4 r, List.mem_map_of_mem (by simpa using inside), (reads r).mp matches_, ?_, fun r' inside' matches' => ?_⟩
  · exact congrArg UScalar.bv is
  · obtain ⟨row, at_, rfl⟩ := List.mem_map.mp inside'
    exact longest row (by simpa using at_) ((reads row).mpr matches')

#print axioms IpEvolvedState.QuietEnd4.of_suppressed
#print axioms IpEvolvedState.QuietEnd4.of_noErrorAbout
#print axioms IpEvolvedState.takenFor4_taking
#print axioms selectRoute4_longest

end StackGlue.Poll
