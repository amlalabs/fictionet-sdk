import IpLayer.Lemmas.SpecFields.WholeAnyIds4
import IpLayer.Top.Rfc.Hosts
import IpLayer.Step.AnyIp
import IpLayer.Step.Setters

/-! # The setter calls on the IP relation

A call that sets the loopback setting, `any_ip` or the IPv4 reassembly time-out appends one command to the
layer history and one event to the IP host log, and the host the log runs under changes with a new
loopback setting or time-out (`Ev.SetsHost`). A refused time-out also answers `refused` (`Up.timeoutRefused`). The relation
holds after any number of such calls: the configuration it is held for is the one the calls leave,
which `GatewayOf` allows. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerReassemble
open IpLayerSend IpLayerV4 IpLayerV6 IpLayerId4
open Machines.Calls
open FictionetSpec.Ip FictionetSpec.Ip.Host
open RfcFormIpReading

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- One more event that changes the host the log runs under and owes nothing, taken under the configuration the
host has now, extends a run; the host then has the configuration `c'` the invariant holds for. -/
theorem IpRelPre.snoc_sets_host
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {H : Whole.Hosts}
    {c₀ c c' : Config} {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32} {g6 : List U128}
    {ct : Whole.State → Prop} {zeroOk : FictionetSpec.Ip.Host.Zero → Prop}
    {s s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {l : List Whole.Ev} {h : List IpEv}
    {q q' : Whole.State} {e : Whole.Ev}
    (hH : HostsOf H c₀ e4 g4 g6) (hc' : GatewayOf c₀ c')
    (r : IpRelPre mem H c e4 e6 g4 g6 ct zeroOk s l h q)
    (st : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q e q') (hr : ¬ e.Reconfig)
    (inv' : IpInv mem c' e4 e6 g4 g6 s' q') (same : s'.host.ident4 = s.host.ident4) (clock : s'.host.now = s.host.now)
    (silent : e.Silent4 := by rfl) (key : counterOf c' = counterOf c := by rfl) :
    DrawsRun H ct (counterOf c') (hostIds s'.host) (l ++ [e]) q' ∧
      HostIs mem H q' (hostOf c' e4 e6 g4 g6) :=
  ⟨key ▸ r.runs.snoc (Whole.StepAnyIds4.host (.of_step (by rw [r.host.now]; exact st)) hr) (IdsStep.kept silent same clock),
    hostsOf_now hH hc' inv'.six inv'.gateway4 inv'.loopback inv'.timeout4, r.host.grows,
    (IpLayerOwedSource.step_owedSource st r.host.owed : ∀ f ∈ q'.owed,
      IpLayerOwedSource.OwedSourceHeld (hostOf c e4 e6 g4 g6) f)⟩

/-- The configuration with a new loopback setting or reassembly time-out is still `c₀`'s with
its own IPv6 gateway, loopback setting and time-out. -/
theorem gatewayOf_setHost {c₀ c : Config} (hc : GatewayOf c₀ c) (b : Bool) (ms : U64) :
    GatewayOf c₀ { c with loopback := b, reassembly_timeout_ms := ms } := by
  unfold GatewayOf at hc ⊢
  rw [hc]

/-- The configuration with a new `any_ip` is still `c₀`'s with its own. -/
theorem gatewayOf_anyIp {c₀ c : Config} (hc : GatewayOf c₀ c) (on : Bool) :
    GatewayOf c₀ { c with any_ip := on } := by
  unfold GatewayOf at hc ⊢
  rw [hc]

/-- The native `any_ip` setter appends one command to the layer history and one event to the IP
host log. The clock stays, the messages owed stay, and it emits no answer. -/
theorem ipRelHosts_set_any_ip
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {hosts : Whole.Hosts}
    {c₀ : Config} {e4 : List Cidr4} {g4 : List U32} {g6 : List U128}
    {ct : Whole.State → Prop} {ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {log : List Whole.Ev} {calls : List IpEv}
    (configured : HostsOf hosts c₀ e4 g4 g6)
    (live : IpRelHosts mem hosts c₀ e4 g4 g6 ct ip log calls) (now : U64) (on : Bool) :
    ∃ written, Ip.set_any_ip mem ip now on = ok written ∧
      IpRelHosts mem hosts c₀ e4 g4 g6 ct written
        (log ++ [.setAnyIp on]) (calls ++ [.above (.call (.anyIp on))]) := by
  obtain ⟨c, e6, gw, q, live⟩ := live
  obtain ⟨written, q', post⟩ :=
    IpLayerSend.set_any_ip_spec mem c e4 e6 g4 g6 ip q live.inv live.host.owed now on
  have next : q' = { q with anyIp := on } := post.step
  have gw' : GatewayOf c₀ { c with any_ip := on } := gatewayOf_anyIp gw on
  obtain ⟨runs, host⟩ := live.snoc_sets_host configured gw' post.step
    (by simp [Whole.Ev.Reconfig]) post.inv post.ident4_eq post.clock
  have kept := kept_step
    (xs := [.above (.call (.anyIp on))])
    (runs.runs) live.kept
    (by simp [tookBelow, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
    (by simp [tookAbove, ipReading, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
    (by simp [ups, Ev.asUp, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
    (by simp [downs, Ev.asDown, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
  refine ⟨written, post.set_eq, { c with any_ip := on }, e6, gw', q',
    ⟨⟨runs, host, post.inv, ?_, kept, ?_⟩, ?_⟩⟩
  · rw [next]
    exact live.v6_entries
  · rw [post.clock, live.now_eq, latest_append, latest_singleton_none _ _ rfl, Nat.max_zero]
  · rw [next, post.clock]
    exact live.aged

/-- `Ip.any_ip` answers the RFC state's `any_ip` in every state the IP relation relates. -/
theorem IpRelAt.any_ip_answers
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {H : Whole.Hosts}
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32} {g6 : List U128}
    {ct : Whole.State → Prop} {zeroOk : FictionetSpec.Ip.Host.Zero → Prop}
    {ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {l : List Whole.Ev} {h : List IpEv} {q : Whole.State}
    (r : IpRelAt mem H c e4 e6 g4 g6 ct zeroOk ip l h q) : Ip.any_ip mem ip = ok q.anyIp := by
  unfold Ip.any_ip
  rw [r.inv.anyIp, r.inv.cfgEq]

/-- The native loopback setter appends one command to the layer history and one event to the IP
host log. It uses the existing clock and emits no answer. -/
theorem ipRelHosts_set_loopback
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {hosts : Whole.Hosts}
    {c₀ : Config} {e4 : List Cidr4} {g4 : List U32} {g6 : List U128}
    {ct : Whole.State → Prop} {ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {log : List Whole.Ev} {calls : List IpEv}
    (configured : HostsOf hosts c₀ e4 g4 g6)
    (live : IpRelHosts mem hosts c₀ e4 g4 g6 ct ip log calls) (on : Bool) :
    ∃ written, Ip.set_loopback mem ip on = ok written ∧
      IpRelHosts mem hosts c₀ e4 g4 g6 ct written
        (log ++ [.setLoopback on]) (calls ++ [.above (.call (.loopback on))]) := by
  obtain ⟨c, e6, gw, q, live⟩ := live
  obtain ⟨written, q', post⟩ := IpLayerSend.set_loopback_spec mem c e4 e6 g4 g6 ip q live.inv on
  have next : q' = { q with loopback := on } := post.step
  have sameClock : written.host.now = ip.host.now := by
    have native := post.set_eq
    unfold Ip.set_loopback at native
    rw [← Library.ok_inj native]
  have gw' : GatewayOf c₀ { c with loopback := on } :=
    gatewayOf_setHost gw on c.reassembly_timeout_ms
  obtain ⟨runs, host⟩ := live.snoc_sets_host configured gw' post.step
    (by simp [Whole.Ev.Reconfig]) post.inv post.ident4_eq sameClock
  have kept := kept_step
    (xs := [.above (.call (.loopback on))])
    (runs.runs) live.kept
    (by simp [tookBelow, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
    (by simp [tookAbove, ipReading, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
    (by simp [ups, Ev.asUp, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
    (by simp [downs, Ev.asDown, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
  refine ⟨written, post.set_eq, { c with loopback := on }, e6, gw', q',
    ⟨⟨runs, host, post.inv, ?_, kept, ?_⟩, ?_⟩⟩
  · rw [next]
    exact live.v6_entries
  · rw [sameClock, live.now_eq, latest_append, latest_singleton_none _ _ rfl, Nat.max_zero]
  · rw [next, sameClock]
    exact live.aged

/-- The native reassembly time-out setter appends one command to the layer history and one event
to the IP host log, taken exactly when `reassemblyTimeoutOk` takes the time-out. It uses the
existing clock; a refused time-out answers `refused`. -/
theorem ipRelHosts_set_reassembly_timeout
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {hosts : Whole.Hosts}
    {c₀ : Config} {e4 : List Cidr4} {g4 : List U32} {g6 : List U128}
    {ct : Whole.State → Prop} {ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {log : List Whole.Ev} {calls : List IpEv}
    (configured : HostsOf hosts c₀ e4 g4 g6)
    (live : IpRelHosts mem hosts c₀ e4 g4 g6 ct ip log calls) (ms : U64) :
    ∃ written, Ip.set_reassembly_timeout_ms mem ip ms = ok (reassemblyTimeoutOk ms.val, written) ∧
      IpRelHosts mem hosts c₀ e4 g4 g6 ct written
        (log ++ [.setReassemblyTimeout ms.val (reassemblyTimeoutOk ms.val)])
        (calls ++ .above (.call (.reassemblyTimeout ms)) ::
          if reassemblyTimeoutOk ms.val then [] else [.up (.answer .refused)]) := by
  obtain ⟨c, e6, gw, q, live⟩ := live
  obtain ⟨accepted, written, q', post⟩ :=
    IpLayerSend.set_reassembly_timeout_ms_spec mem c e4 e6 g4 g6 ip q live.inv ms
  have native := post.set_eq
  have step := post.step
  have inv := post.inv
  obtain rfl := post.accepted_eq
  refine ⟨written, native, ?_⟩
  have sameClock : written.host.now = ip.host.now := by
    unfold Ip.set_reassembly_timeout_ms at native
    obtain ⟨half, -, rest⟩ := CodecMeaning.bind_eq_ok native
    split at rest <;> (have e := (Prod.mk.inj (Library.ok_inj rest)).2; rw [← e])
  cases hacc : reassemblyTimeoutOk ms.val with
  | true =>
    rw [hacc] at step inv
    have taken := step.2
    rcases taken with yes | no
    · have next := yes.2
      have gw' : GatewayOf c₀ { c with reassembly_timeout_ms := ms } :=
        gatewayOf_setHost gw c.loopback ms
      obtain ⟨runs, host⟩ := live.snoc_sets_host configured gw' step
        (by simp [Whole.Ev.Reconfig]) inv post.ident4_eq sameClock
      have kept := kept_step
        (xs := [.above (.call (.reassemblyTimeout ms))])
        (runs.runs) live.kept
        (by simp [tookBelow, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
        (by simp [tookAbove, ipReading, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
        (by simp [ups, Ev.asUp, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
        (by simp [downs, Ev.asDown, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
      refine ⟨{ c with reassembly_timeout_ms := ms }, e6, gw', q',
        ⟨⟨runs, host, inv, ?_, by simpa using kept, ?_⟩, ?_⟩⟩
      · rw [next]
        exact live.v6_entries
      · rw [sameClock, live.now_eq, latest_append, latest_singleton_none _ _ rfl, Nat.max_zero]
      · rw [next, sameClock]
        exact live.aged
    · have refused : reassemblyTimeoutOk ms.val = false := no.1
      rw [hacc] at refused; cases refused
  | false =>
    rw [hacc] at step inv
    have taken := step.2
    rcases taken with yes | no
    · have taken : reassemblyTimeoutOk ms.val = true := yes.1
      rw [hacc] at taken; cases taken
    · have next := no.2
      obtain ⟨runs, host⟩ := live.snoc_sets_host configured gw step
        (by simp [Whole.Ev.Reconfig]) inv post.ident4_eq sameClock
      have kept := kept_step
        (xs := [.above (.call (.reassemblyTimeout ms)), .up (.answer .refused)])
        (runs.runs) live.kept
        (by simp [tookBelow, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
        (by simp [tookAbove, ipReading, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
        (.cons trivial .nil)
        (by simp [downs, Ev.asDown, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
      refine ⟨c, e6, gw, q', ⟨⟨runs, host, inv, ?_, by simpa using kept, ?_⟩, ?_⟩⟩
      · rw [next]
        exact live.v6_entries
      · rw [sameClock, live.now_eq, latest_append, latest_singleton_none _ _ rfl, Nat.max_zero]
      · rw [next, sameClock]
        exact live.aged

end IpLayerTop
