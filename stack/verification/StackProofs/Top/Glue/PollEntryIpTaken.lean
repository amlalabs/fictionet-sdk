import StackProofs.Top.Glue.PollEntryIpEvolvedState

/-! The RFC host for one step with an address the host only takes in.

Under `any_ip` a host takes in a unicast address it does not hold when that address's longest
live static route names an address it does hold. For the one step that deals with such an
address, it counts as the host's own, as `hostConfigWithStatic` lets a static route's router
count as the default router. An ICMPv6 error about a packet to it goes from an address the
host holds (RFC 4443 2.2 (b)), so there the host is read as it is. With nothing taken in
every rule here is the one there is. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerSend IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace StackGlue.Poll

/-- Override only the default router list of `cfg` for a single static-route-selected
step, leaving all addresses, masks, MTU, timeouts, and upper protocols unchanged. -/
def hostConfigWithStatic (cfg : HostConfig) (sg4 : Option U32) (sg6 : Option U128) : HostConfig :=
  { cfg with
    gateways4 := match sg4 with | none => cfg.gateways4 | some gw => [natBytes 4 gw.val]
    gateways6 := match sg6 with | none => cfg.gateways6 | some gw => [natBytes 16 gw.val] }

theorem hostConfigWithStatic_timeout (cfg : HostConfig) (sg4 : Option U32) (sg6 : Option U128)
    (k : Key) :
    FictionetSpec.Ip.Host.timeout (hostConfigWithStatic cfg sg4 sg6) k =
      FictionetSpec.Ip.Host.timeout cfg k := by
  cases k <;> rfl

/-- The addresses a step counts as the host's own though it only takes them in: at most one
of each family. `connected` says that the IPv4 one reaches the step's destination without a
router. -/
structure TakenAddress where
  v4 : Option U32 := none
  connected : Bool := false
  v6 : Option U128 := none

def TakenAddress.names4 (taken : TakenAddress) (address : List UInt8) : Bool :=
  taken.v4.any fun own => address == natBytes 4 own.val

def TakenAddress.names6 (taken : TakenAddress) (address : List UInt8) : Bool :=
  taken.v6.any fun own => address == natBytes 16 own.val

/-- `cfg` with the addresses `taken` among the host's own. The host has no network mask for
an address it only takes in: every other address is off its network, or with `connected`
the step's destination is on one of the host's. As its own the address is on a network, of
no other address. The test whether a source is one of the
host's is about the addresses it holds, so `Taking.source` makes it instead. -/
def hostConfigTaking (cfg : HostConfig) (taken : TakenAddress) : HostConfig :=
  { cfg with
    local4 := fun address => cfg.local4 address || taken.names4 address
    masks4 := fun address =>
      if taken.names4 address then [if taken.connected then 0#32 else BitVec.allOnes 32]
      else cfg.masks4 address
    onNet4 := fun address => cfg.onNet4 address || taken.v4.any fun own => BitVec.ofNat 32 (be32 address 0) == own.bv
    own6 := fun address => cfg.own6 address || taken.names6 address
    rejectOwnSource4 := cfg.rejectOwnSource4 && taken.v4.isNone }

theorem hostConfigTaking_none (cfg : HostConfig) : hostConfigTaking cfg {} = cfg := by
  simp [hostConfigTaking, TakenAddress.names4, TakenAddress.names6]

theorem hostConfigTaking_timeout (cfg : HostConfig) (taken : TakenAddress) (k : Key) :
    FictionetSpec.Ip.Host.timeout (hostConfigTaking cfg taken) k =
      FictionetSpec.Ip.Host.timeout cfg k := by
  cases k <;> rfl

/-- The host `st` takes in the IPv4 address `address` by its routes at the clock `at_`. -/
def IpEvolvedState.takes4 (st : IpEvolvedState) (at_ : U64) (address : U32) : Bool :=
  st.anyIp && unicastSource4 address &&
    (selectRoute4 st.routes4 address at_).any fun router =>
      st.addrs4.any fun cidr => decide (cidr.address = router)

/-- The host `st` takes in the IPv6 address `address` by its routes at the clock `at_`. -/
def IpEvolvedState.takes6 (st : IpEvolvedState) (at_ : U64) (address : U128) : Bool :=
  st.anyIp && unicastSource6 address &&
    (selectRoute6 st.routes6 address at_).any fun router =>
      st.q.six.held.any fun held => held.1 == natBytes 16 router.val

/-- The host's own reading takes in the same IPv4 addresses. -/
theorem IpEvolvedState.takes4_view {st : IpEvolvedState} {view : IpAdmissionView}
    (anyIp : view.config.any_ip = st.anyIp) (addresses : view.addresses4 = st.addrs4)
    (routes : view.routes4 = st.routes4) (address : U32) :
    st.takes4 view.stored address = view.takes4 address := by
  unfold takes4 IpAdmissionView.takes4
  rw [anyIp, routes, ← addresses]
  rfl

theorem IpEvolvedState.takes6_view {st : IpEvolvedState} {view : IpAdmissionView}
    (anyIp : view.config.any_ip = st.anyIp)
    (addresses : st.q.six.held = view.addresses6.map cidr6Of)
    (routes : view.routes6 = st.routes6) (address : U128) :
    (view.holds6 address || st.takes6 view.stored address) = view.sends6 address := by
  have fits (a : U128) : a.val < 256 ^ 16 := by have := u128_lt a; norm_num at *; omega
  have names (router : U128) : (st.q.six.held.any fun held => held.1 == natBytes 16 router.val) =
      view.holds6 router := by
    rw [addresses, List.any_map]
    unfold IpAdmissionView.holds6
    congr 1
    funext cidr
    have key : natBytes 16 cidr.address.val = natBytes 16 router.val ↔ cidr.address = router :=
      ⟨fun h => UScalar.eq_of_val_eq (natBytes_inj 16 _ _ (fits _) (fits _) h), fun h => by rw [h]⟩
    show (natBytes 16 cidr.address.val == natBytes 16 router.val) = decide (cidr.address = router)
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
    exact key
  unfold takes6 IpAdmissionView.sends6
  rw [anyIp, routes]
  simp only [names]

/-- A step may count `taken` as the host's own: the host takes the addresses in by its
routes at the clock `at_`, and does not hold them. An arriving datagram `datagram` is taken
in only from a source the host accepts. -/
structure IpEvolvedState.Taking (c₀ : Config) (st : IpEvolvedState) (at_ : U64)
    (taken : TakenAddress) (datagram : Option (List UInt8)) : Prop where
  v4 : ∀ address, taken.v4 = some address → st.takes4 at_ address = true ∧
    (st.hostConfig c₀).local4 (natBytes 4 address.val) = false
  v6 : ∀ address, taken.v6 = some address → st.takes6 at_ address = true ∧
    (st.hostConfig c₀).own6 (natBytes 16 address.val) = false
  source : taken.v4.isSome = true → ∀ p, datagram = some p →
    ((st.hostConfig c₀).rejectOwnSource4 && (st.hostConfig c₀).local4 (source4 p)) = false

/-- The datagram an event is about, when one arrives. -/
def arrivingDatagram : Whole.Ev → Option (List UInt8)
  | .recv4 p _ _ | .icmp4 _ p _ _ _ _ | .frag4 _ p _ | .discardOverlap4 _ p _
  | .evictReasm4 _ p _ _ => some p
  | _ => none

/-- `Whole.Reject6` for a packet accepted by the host `wide`: the report is sent from the
addresses of `cfg`. -/
def Reject6From (wide cfg : HostConfig) (ch : Whole.Choices) (now : Nat) (past : List Nat)
    (p : List UInt8) (group : Bool) (e : Ipv6Error) (owe : Option StackBoundary.Frame) : Prop :=
  Addressed6 wide p ∧
  ∃ report, Icmp6RejectionReport (protocolConfig6 cfg) (nodeAddresses cfg)
    ⟨p, group, cfg.anycast6 (source6 p), false⟩ e ch.burst ch.perSecond (now / ch.tickMs)
    (past.map (· / ch.tickMs)) report ∧
    match report, owe with
    | none, none => True
    | some (out, _), some f => f.bytes = out ∧ f.tos = trafficClass6 out
    | _, _ => False

/-- The addresses of `wide` for an error about a packet it accepted. An address that `cfg` only takes
in is one the node answers to and no unicast address of its own, as an anycast address is: the packet
was destined for the node, and the error goes from an address the node holds (RFC 4443 2.2 (b)). -/
def errorAddresses6 (wide cfg : HostConfig) : Ipv6NodeAddresses :=
  { nodeAddresses wide with
    ownAnycast := fun a => cfg.anycast6 (natBytes 16 a.toNat) = true ∨
      (wide.own6 (natBytes 16 a.toNat) = true ∧ cfg.own6 (natBytes 16 a.toNat) = false) }

theorem errorAddresses6_self (cfg : HostConfig) : errorAddresses6 cfg cfg = nodeAddresses cfg := by
  have same : (fun a : BitVec 128 => cfg.anycast6 (natBytes 16 a.toNat) = true ∨
      (cfg.own6 (natBytes 16 a.toNat) = true ∧ cfg.own6 (natBytes 16 a.toNat) = false)) =
      fun a => cfg.anycast6 (natBytes 16 a.toNat) = true := by
    funext a
    cases cfg.own6 (natBytes 16 a.toNat) <;> simp
  unfold errorAddresses6
  rw [same]
  rfl

/-- `Whole.HandBack6` for a packet accepted by the host `wide`: the report is sent from the
addresses of `cfg`. -/
def HandBack6From (wide cfg : HostConfig) (ch : Whole.Choices) (now : Nat) (past : List Nat)
    (p : List UInt8) (group : Bool) (why : Whole.HandBack) (owe : Option StackBoundary.Frame) :
    Prop :=
  ∃ protocol position, Accepted6 wide p protocol position ∧
    let cfg' := match why with
      | .noTransport => { cfg with upper6 := fun n => decide (n ≠ protocol) && cfg.upper6 n }
      | .noPort => cfg
    ∃ cause report, (why = .noPort → cause = Icmp6Cause.portUnreachable) ∧
      (why = .noTransport → ∃ ptr, cause = Icmp6Cause.headerError (.nextHeaderUnrecognized ptr)) ∧
      Icmp6ReportFor (protocolConfig6 cfg') (errorAddresses6 wide cfg)
        ⟨p, group, cfg.anycast6 (source6 p), false⟩
        cause False ch.burst ch.perSecond (now / ch.tickMs) (past.map (· / ch.tickMs)) report ∧
      match report, owe with
      | none, none => True
      | some (out, _), some f => f.bytes = out ∧ f.tos = trafficClass6 out
      | _, _ => False

theorem reject6From_self {cfg : HostConfig} {ch : Whole.Choices} {now : Nat} {past : List Nat}
    {p : List UInt8} {group : Bool} {e : Ipv6Error} {owe : Option StackBoundary.Frame} :
    Reject6From cfg cfg ch now past p group e owe ↔ Whole.Reject6 cfg ch now past p group e owe :=
  Iff.rfl

theorem handBack6From_self {cfg : HostConfig} {ch : Whole.Choices} {now : Nat} {past : List Nat}
    {p : List UInt8} {group : Bool} {why : Whole.HandBack} {owe : Option StackBoundary.Frame} :
    HandBack6From cfg cfg ch now past p group why owe ↔
      Whole.HandBack6 cfg ch now past p group why owe := by
  unfold HandBack6From
  rw [errorAddresses6_self]
  exact Iff.rfl

/-- `Whole.Step` of a host that counts the addresses of `wide` as its own and sends ICMPv6
errors from those of `cfg`. Only the three events with an ICMPv6 error have a rule of their
own; every other event is `Whole.Step wide`. -/
def TakenStep (wide cfg : HostConfig) (ch : Whole.Choices) (q : Whole.State) :
    Whole.Ev → Whole.State → Prop
  | .reject6 now p group e owe, q' =>
      (Reject6From wide cfg ch now q.errors6 p group e owe ∨
        (owe = none ∧ Addressed6 wide p ∧
          ((¬ ∃ a, (nodeAddresses cfg).ownUnicast a) ∨
           (∃ f, Reject6From wide cfg ch now q.errors6 p group e (some f) ∧
             ¬ ∃ hop, FirstHop cfg q.paths (Whole.key6 f.bytes) hop)))) ∧
        q' = { q.owe q.paths owe with errors6 := q.errors6 ++ (owe.map (fun _ => now)).toList }
  | .handBack6 now p link why owe, q' =>
      (HandBack6From wide cfg ch now q.errors6 p (link != .unicast) why owe ∨
        (owe = none ∧
          ((¬ ∃ a, (nodeAddresses cfg).ownUnicast a) ∨
           (∃ f, HandBack6From wide cfg ch now q.errors6 p (link != .unicast) why (some f) ∧
             ¬ ∃ hop, FirstHop cfg q.paths (Whole.key6 f.bytes) hop)))) ∧
        q' = { q.owe q.paths owe with errors6 := q.errors6 ++ (owe.map (fun _ => now)).toList }
  | .completeReasmReject6 now k full group e owe, q' =>
      ∃ r n z body code, (k, r) ∈ q.reasm ∧ (∃ s d i, k = .v6 s d i) ∧
        r.abandoned = false ∧ ¬ r.TooLong ∧
        Finished r n z ∧ Reassembles r.fragments n body ∧ ReassemblyEcn r.fragments code ∧
        full = rebuildEcn6 z body code ∧ group = z.linkGroup ∧
        (Reject6From wide cfg ch now q.errors6 full group e owe ∨
          (owe = none ∧ Addressed6 wide full ∧
            ((¬ ∃ a, (nodeAddresses cfg).ownUnicast a) ∨
             (∃ f, Reject6From wide cfg ch now q.errors6 full group e (some f) ∧
               ¬ ∃ hop, FirstHop cfg q.paths (Whole.key6 f.bytes) hop)))) ∧
        q' = { q.owe q.paths owe with
          reasm := q.reasm.filter (fun p => decide (p.1 ≠ k)),
          errors6 := q.errors6 ++ (owe.map (fun _ => now)).toList,
          held := if q.held = some k then none else q.held }
  | ev, q' => Whole.Step wide ch q ev q'

/-- With nothing taken in it is the step there is. -/
theorem takenStep_self {cfg : HostConfig} {ch : Whole.Choices} {q q' : Whole.State}
    {ev : Whole.Ev} : TakenStep cfg cfg ch q ev q' ↔ Whole.Step cfg ch q ev q' := by
  cases ev with
  | handBack6 _ _ _ _ _ =>
    unfold TakenStep
    simp only [handBack6From_self]
    exact Iff.rfl
  | _ => exact Iff.rfl

/-- An input that may wait while the ring of owed messages is full, at the time `t`: one that concerns
IP's control messages only, for the host that accepts it. That host may take one address in, by its
routes at that very time. -/
def IpEvolvedState.ControlOnlyAt (c₀ : Config) (st : IpEvolvedState) (t : Nat) (b : Whole.Below) :
    Prop :=
  ∃ address : Option U128,
    (∀ d, address = some d → ∃ clock : U64, clock.val = t ∧ st.takes6 clock d = true) ∧
      Whole.controlOnly (hostConfigTaking (st.hostConfig c₀) { v6 := address }) [] b

theorem IpEvolvedState.controlOnlyAt_held {c₀ : Config} {st : IpEvolvedState} {t : Nat}
    {b : Whole.Below} (control : Whole.controlOnly (st.hostConfig c₀) [] b) :
    st.ControlOnlyAt c₀ t b :=
  ⟨none, (fun _ none => by cases none), by rw [hostConfigTaking_none]; exact control⟩

/-- With `any_ip` off it is what it was: a control message for the configured host. -/
theorem IpEvolvedState.controlOnlyAt_off {c₀ : Config} {st : IpEvolvedState} {t : Nat}
    {b : Whole.Below} (off : st.anyIp = false) :
    st.ControlOnlyAt c₀ t b ↔ Whole.controlOnly (st.hostConfig c₀) [] b := by
  refine ⟨fun ⟨address, takes, control⟩ => ?_, controlOnlyAt_held⟩
  cases address with
  | none => rwa [hostConfigTaking_none] at control
  | some d =>
    obtain ⟨_, _, taken⟩ := takes d rfl
    simp [takes6, off] at taken

#print axioms IpEvolvedState.controlOnlyAt_off
#print axioms hostConfigTaking_none
#print axioms IpEvolvedState.takes4_view
#print axioms IpEvolvedState.takes6_view
#print axioms takenStep_self

end StackGlue.Poll
