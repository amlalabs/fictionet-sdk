import StackProofs.Top.Glue.PollEntryIpNativeMinMtuInv
import StackProofs.Top.Glue.PollEntryIpTimedEvents
import StackProofs.Top.Glue.PollEntryIpIdentificationRule

/-! `set_reassembly_timeout_ms` on the native IP invariant. The host stores the new timeout,
whatever it is, and touches no reassembly: each that is open keeps its own. The smallest
timeout set can only fall, so the datagram lifetime read from it does not grow and the
identifications sent before stay right; the greatest can only rise, and bounds each hold. -/

open Aeneas Aeneas.Std Result fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- The host's IP state with the reassembly timeout `ms` stored. -/
def withTimeout (s : StackDriven.IpState R MB) (ms : U64) : StackDriven.IpState R MB :=
  { s with host := { s.host with config := { s.host.config with reassembly_timeout_ms := ms } } }

/-- The times after `ms` is set, where the open reassemblies go by `life`. -/
def IpTimes.after (times : IpTimes) (ms : U64) (life : Key → Nat → Nat) : IpTimes :=
  ⟨ms, greatestTimeoutAfter times.greatest ms, life⟩

/-- The same table, for a reading of the lifetimes that gives each open reassembly the same. -/
theorem IpTimes.Slots.of_life {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {table : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {qr : List (Key × Reassembly)}
    {times times' : IpTimes} (slots : times.Slots mem table qr)
    (same : ∀ k r, (k, r) ∈ qr → times'.life k r.first = times.life k r.first) : times'.Slots mem table qr := by
  obtain ⟨cfg, life, own, inv⟩ := slots
  exact ⟨cfg, life, fun k r inside => (own k r inside).trans (same k r inside).symm, inv⟩

/-- Two readings of the times with the same stored and greatest timeout, and the same lifetime
for each open reassembly and every IPv6 key, are one to the invariant. -/
theorem IpNativeEvolvedInv.retime {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State} {times times' : IpTimes}
    (inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q (times := times))
    (stored : times'.stored = times.stored) (greatest : times'.greatest = times.greatest)
    (same : ∀ k r, (k, r) ∈ q.reasm → times'.life k r.first = times.life k r.first)
    (life6 : ∀ src dst id first, times'.life (.v6 src dst id) first = 60000) :
    IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q (times := times') :=
  { inv with
    stored := by rw [stored]; exact inv.stored
    within := ⟨by rw [stored]; exact inv.within.least, by rw [stored, greatest]; exact inv.within.greatest, life6⟩
    slots := inv.slots.of_life same
    ident4Clock := by rw [IpTimes.longestHold, greatest]; exact inv.ident4Clock
    ident4Deadline := by rw [IpTimes.longestHold, greatest]; exact inv.ident4Deadline }

/-- At the start no timeout was set and no reassembly is open: the configured times are the
state's own. -/
theorem IpNativeEvolvedInv.at_start {c₀ c : Config} {e4₀ e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4₀ g4 : List U32} {g6₀ g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop} {s : StackDriven.IpState R MB} {st : IpEvolvedState}
    (start : ipEvolvedStart c₀ e4₀ g4₀ g6₀ six₀ ctor st)
    (configured : c.reassembly_timeout_ms = st.leastTimeout4)
    (inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s st.q) :
    IpNativeEvolvedInv (times := st.times) c e4 e6 r4 r6 g4 g6 s st.q := by
  obtain ⟨⟨_, _, _, _, now, _, least, greatest⟩, _, _, _, initial, _⟩ := start
  have none_ : st.q.reasm = [] := initial.2.2.2.2.2.2.1
  refine inv.retime ?_ ?_ (fun k r inside => by rw [none_] at inside; cases inside) fun _ _ _ _ => rfl
  · exact now.trans (least.symm.trans configured.symm)
  · exact greatest.trans (least.symm.trans configured.symm)

theorem IpNativeEvolvedInv.with_timeout {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State} {times : IpTimes}
    (inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q (times := times)) (ms : U64) {life : Key → Nat → Nat}
    (same : ∀ k r, (k, r) ∈ q.reasm → life k r.first = times.life k r.first)
    (life6 : ∀ src dst id first, life (.v6 src dst id) first = 60000) :
    IpNativeEvolvedInv { c with reassembly_timeout_ms := leastTimeoutAfter c.reassembly_timeout_ms ms }
      e4 e6 r4 r6 g4 g6 (withTimeout s ms) q (times := times.after ms life) := by
  have least := leastTimeoutAfter_val c.reassembly_timeout_ms ms
  have greatest := greatestTimeoutAfter_val times.greatest ms
  have positive := inv.cfgOk.reassembly_timeout_pos
  have was := inv.within.least
  have below := inv.within.greatest
  let c' : Config := { c with reassembly_timeout_ms := leastTimeoutAfter c.reassembly_timeout_ms ms }
  have shorter : (hostOf c' e4 e6 g4 g6).mdl ≤ (hostOf c e4 e6 g4 g6).mdl := by
    show max 120000 (max 1 (leastTimeoutAfter c.reassembly_timeout_ms ms).val) ≤
      max 120000 (max 1 c.reassembly_timeout_ms.val)
    omega
  have longer : times.longestHold ≤ (times.after ms life).longestHold := by
    show max 120000 (max 1 times.greatest.val) ≤
      max 120000 (max 1 (greatestTimeoutAfter times.greatest ms).val)
    omega
  exact {
    memLaws := inv.memLaws
    stored := by show { s.host.config with reassembly_timeout_ms := ms } = _; rw [inv.stored]; rfl
    within := by
      constructor
      · show (leastTimeoutAfter c.reassembly_timeout_ms ms).val ≤ max 1 ms.val; omega
      · show ms.val ≤ (greatestTimeoutAfter times.greatest ms).val; omega
      · exact life6
    cfgOk := { inv.cfgOk with
      mtu_ge := inv.cfgOk.mtu_ge
      reassembly_timeout_pos := by
        show 0 < (leastTimeoutAfter c.reassembly_timeout_ms ms).val; omega }
    pmax := ⟨inv.pmax.payload4, inv.pmax.payload6, inv.pmax.mtu6_eq, inv.pmax.mtu6_floor, inv.pmax.mtu6_le⟩
    addr4 := inv.addr4, addr6 := inv.addr6
    groups4Len := inv.groups4Len, groups4Take := inv.groups4Take
    groups6Len := inv.groups6Len, groups6Take := inv.groups6Take
    last4 := inv.last4, last4Redir := inv.last4Redir, redirGateway := inv.redirGateway
    routeCache := ⟨inv.routeCache.last4_empty, inv.routeCache.last6_valid⟩
    slots := inv.slots.of_life same
    owed := inv.owed, icmpCountHalf := inv.icmpCountHalf, icmpSizeMtu := inv.icmpSizeMtu
    icmpSizeMax := inv.icmpSizeMax, owedWire := inv.owedWire
    limit := inv.limit, limit4 := inv.limit4, limitLeNow := inv.limitLeNow, nowBelowMax := inv.nowBelowMax
    paths := ⟨inv.paths.failed, inv.paths.learned, inv.paths.entries6, inv.paths.entries4, inv.paths.inForce⟩
    ident4Valid := inv.ident4Valid
    ident4Clock := inv.ident4Clock.widen shorter longer
    ident4Deadline := inv.ident4Deadline.trans (Nat.add_le_add_left longer _)
    sent4Ids := identificationHistory_shorter inv.sent4Ids
      (lt_of_lt_of_le (by decide) (le_max_left 120000 _)) shorter
    heldNone := inv.heldNone
    routes4Len := inv.routes4Len, routes4Take := inv.routes4Take
    routes6Len := inv.routes6Len, routes6Take := inv.routes6Take
    expiry6Min := inv.expiry6Min, expiry4Min := inv.expiry4Min, agedLe := inv.agedLe
    slotsFrozen := inv.slotsFrozen, ringFrozen := inv.ringFrozen
    dataRoom := inv.dataRoom, reassemblyData4 := inv.reassemblyData4
    sound := inv.sound, v4Live := inv.v4Live, pmtu := inv.pmtu
    pmtu4 := by
      obtain ⟨entries, view, estimates, floor, stamps⟩ := inv.pmtu4
      exact ⟨entries, view, estimates, floor, stamps⟩
    acquiring4 := inv.acquiring4
    sixLen := inv.sixLen
    six := ⟨inv.six.configured, inv.six.held, inv.six.held_assigned, inv.six.gateway, inv.six.router, inv.six.default⟩
    sixValid := inv.sixValid, holdNone := inv.holdNone }

/-- On the model's state: the event `.set ms` of the routed rule. -/
theorem IpNativeEvolvedInv.set_timeout {c₀ : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {st : IpEvolvedState} {gateway4 : U32} {gateway6 : U128}
    (inv : IpNativeEvolvedInv { st.settings c₀ with gateway4 := gateway4, gateway6 := gateway6 }
      e4 e6 r4 r6 g4 g6 s st.q (times := st.times)) (ms : U64) :
    IpNativeEvolvedInv { (st.setTimeout ms).settings c₀ with gateway4 := gateway4, gateway6 := gateway6 }
      e4 e6 r4 r6 g4 g6 (withTimeout s ms) (st.setTimeout ms).q (times := (st.setTimeout ms).times) :=
  inv.with_timeout ms (fun _ _ inside => st.setTimeout_lifetime ms inside) fun _ _ _ _ => rfl

/-- The event `.closed k`: the older timeout of a reassembly that is no longer open is
forgotten, and the host does nothing. -/
theorem IpNativeEvolvedInv.forget_timeout {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {st : IpEvolvedState} {k : Key}
    (inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s st.q (times := st.times))
    (closed : ∀ r, (k, r) ∉ st.q.reasm) :
    IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s (st.forgetTimeout k).q (times := (st.forgetTimeout k).times) :=
  { inv with
    stored := inv.stored
    within := ⟨inv.within.least, inv.within.greatest, fun _ _ _ _ => rfl⟩
    slots := inv.slots.of_life fun _ _ inside => st.forgetTimeout_lifetime closed inside }

#print axioms IpNativeEvolvedInv.with_timeout
#print axioms IpNativeEvolvedInv.set_timeout
#print axioms IpNativeEvolvedInv.forget_timeout

end StackGlue.Poll
