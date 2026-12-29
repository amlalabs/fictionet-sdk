import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.PollEntryIpNativeMinMtuInv
import StackProofs.Effect.SetReassemblyTimeout

/-! `set_reassembly_timeout` on the native IP invariant and on the RFC model. The stack hands IP
the duration's whole milliseconds (`StackEffect.millis`). IP takes the timeouts
`RfcFormIpReading.reassemblyTimeoutOk` takes: it stores one in its configuration, the
RFC state stores it as `timeout4`, and no open reassembly changes (each keeps its own deadline).
A refused timeout changes nothing. -/

open Aeneas Aeneas.Std Result fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host
open StackEffect.Tx (ipMem)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {R MB : Usize}

/-- The host's IP state with the reassembly timeout `ms` stored. -/
def withTimeout (s : StackDriven.IpState R MB) (ms : U64) : StackDriven.IpState R MB :=
  { s with host := { s.host with config := { s.host.config with reassembly_timeout_ms := ms } } }

theorem withReassemblyTimeout_ip (stack : stackOn! lm R MB) (ms : U64) :
    (StackEffect.withReassemblyTimeout stack ms).ip = withTimeout stack.ip ms := rfl

/-- **Frame for a timeout IP takes.** Storing a timeout `reassemblyTimeoutOk` takes changes the
configuration's timeout and the RFC state's, and nothing else the invariant reads. -/
theorem IpNativeEvolvedInv.with_timeout {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q) {ms : U64}
    (taken : RfcFormIpReading.reassemblyTimeoutOk ms.val = true) :
    IpNativeEvolvedInv { c with reassembly_timeout_ms := ms } e4 e6 r4 r6 g4 g6 (withTimeout s ms)
      { q with timeout4 := ms.val } := by
  have bounds : 0 < ms.val ∧ ms.val ≤ U64.max / 2 := by
    simpa [RfcFormIpReading.reassemblyTimeoutOk] using taken
  exact { inv with
    cfgEq := by show { s.host.config with reassembly_timeout_ms := ms } = _; rw [inv.cfgEq]
    timeout4 := rfl
    timeoutHalf := bounds.2
    cfgOk := { inv.cfgOk with reassembly_timeout_pos := bounds.1 }
    pmax := ⟨inv.pmax.payload4, inv.pmax.payload6, inv.pmax.mtu6_eq, inv.pmax.mtu6_floor, inv.pmax.mtu6_le⟩
    routeCache := ⟨inv.routeCache.last4_empty, inv.routeCache.last6_valid⟩
    redirGateway := fun set => { inv.redirGateway set with }
    paths := ⟨inv.paths.failed, inv.paths.learned, inv.paths.entries6, inv.paths.entries4, inv.paths.inForce⟩
    pmtu4 := by
      obtain ⟨entries, view, estimates, floor, stamps⟩ := inv.pmtu4
      exact ⟨entries, view, estimates, floor, stamps⟩ }

/-- **The timeout call on the model.** The model's step for the call is the one the native
answer names, and the invariant holds after it for the settings it leaves. -/
theorem IpNativeEvolvedInv.set_timeout {c₀ : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {st : IpEvolvedState} {gateway4 : U32} {gateway6 : U128} {stack next : stackOn! lm R MB}
    {timeout : time.Duration} {answer : Bool}
    (ran : Stack.set_reassembly_timeout lm.mem stack timeout = ok (answer, next))
    (inv : IpNativeEvolvedInv { st.settings c₀ with gateway4 := gateway4, gateway6 := gateway6 }
      e4 e6 r4 r6 g4 g6 stack.ip st.q) :
    let ms := StackEffect.millis timeout
    let st' := if answer then { st with timeout4 := ms, q := { st.q with timeout4 := ms.val } } else st
    IpSettingStep c₀ st (.timeout ms answer) st' ∧
      IpNativeEvolvedInv { st'.settings c₀ with gateway4 := gateway4, gateway6 := gateway6 }
        e4 e6 r4 r6 g4 g6 next.ip st'.q := by
  intro ms st'
  rcases StackEffect.set_reassembly_timeout_cases ran with ⟨rfl, taken, rfl⟩ | ⟨rfl, refused, rfl⟩
  · exact ⟨IpSettingStep.timeout_iff.mpr ⟨taken.symm, rfl⟩, inv.with_timeout taken⟩
  · exact ⟨IpSettingStep.timeout_iff.mpr ⟨refused.symm, rfl⟩, inv⟩

#print axioms withReassemblyTimeout_ip
#print axioms IpNativeEvolvedInv.with_timeout
#print axioms IpNativeEvolvedInv.set_timeout

end StackGlue.Poll
