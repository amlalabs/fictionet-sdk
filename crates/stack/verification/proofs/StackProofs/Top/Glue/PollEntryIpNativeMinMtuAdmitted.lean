import IpLayer.Lemmas.Queue.Front
import IpLayer.Top.Offered
import IpLayer.Top.Form.Stays
import StackProofs.Top.Glue.PollEntryIpNativeMinMtuCompat
import StackProofs.Top.Glue.PollEntryIpNativeRouted
import StackProofs.Top.Glue.PollIpExpireStep
import IpLayer.Lemmas.Queue.Pop
import StackProofs.Top.Glue.PollEntryIpNativeMinMtuCompat
import StackProofs.Top.Glue.PollEntryIpNativeRouted
import StackProofs.Top.Glue.PollEntryIpNativePreparedEmit
import StackProofs.Top.Glue.PollEntryIpAdmittedClockSpec
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedInv
import StackProofs.Top.Glue.PollDeviceGrantLengths
import StackProofs.Top.Glue.PollEntryIpConfiguredHeaderV4

/-! Ordinary native IP laws and the admitted-clock specification for the full device MTU range. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open fictionet_interface_datagrams (IpSend)
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV4 IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

section NativeOrdinaryAndAdmitted

variable {im : IpMemory}

theorem IpNativeEvolvedInv.with_retry {c e4 e6 r4 r6 g4 g6 s q}
    (h : IpNativeEvolvedInv (im := im) c e4 e6 r4 r6 g4 g6 s q)
    (d : U64) (retry : Option (addresses.Address × layer.Retry)) :
    IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 { s with deferred_at := d, retry := retry } q :=
  { h with pmax := h.pmax.frame rfl rfl rfl
           routeCache := ⟨h.routeCache.last4_empty, h.routeCache.last6_valid⟩ }

/-- `want` writes the time to ask again, which the invariant does not read. -/
theorem IpNativeEvolvedInv.with_wake {c e4 e6 r4 r6 g4 g6 s q}
    (inv : IpNativeEvolvedInv (im := im) c e4 e6 r4 r6 g4 g6 s q) {wake : U64} :
    IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 { s with host := { s.host with want_wake := wake } } q :=
  { inv with
    pmax := inv.pmax.frame rfl rfl rfl
    routeCache := ⟨inv.routeCache.last4_empty, inv.routeCache.last6_valid⟩ }

/-- The invariant does not read which addresses the link refused. -/
theorem IpNativeEvolvedInv.with_refused {c e4 e6 r4 r6 g4 g6 s q}
    (inv : IpNativeEvolvedInv (im := im) c e4 e6 r4 r6 g4 g6 s q) (refused : Array Bool 8#usize) :
    IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6
      { s with host := { s.host with six := { s.host.six with refused } } } q :=
  { inv with
    pmax := inv.pmax.frame rfl rfl rfl
    six := { inv.six with }
    routeCache := ⟨inv.routeCache.last4_empty, inv.routeCache.last6_valid⟩ }

theorem IpNativeEvolvedInv.with_failed_v6 {c e4 e6 r4 r6 g4 g6 s q}
    (h : IpNativeEvolvedInv (im := im) c e4 e6 r4 r6 g4 g6 s q) (tok : U128) :
    IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 { s with failed_v6 := tok } q :=
  { h with pmax := h.pmax.frame rfl rfl rfl
           routeCache := ⟨h.routeCache.last4_empty, h.routeCache.last6_valid⟩ }

theorem IpNativeEvolvedAt.hostConfig_eq
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState im} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    (atSt : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st) :
    st.hostConfig c₀ = hostOf c e4 e6 st.groups4 st.groups6 := by
  unfold IpEvolvedState.hostConfig IpEvolvedState.hosts
  rw [atSt.addrs4Eq]
  exact hostsOfConfig_now atSt.cfgBase atSt.inv.six (atSt.inv.gateway4.trans (congrArg RfcFormIpReading.ipGateway4 (congrArg Config.gateway4 atSt.cfgBase))) atSt.inv.loopback atSt.inv.timeout4

theorem IpNativeEvolvedAt.runsInit
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState im} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    (atSt : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st) :
    IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ l st :=
  runs_any_start atSt.runs

theorem IpNativeEvolvedAt.snoc_any
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState im} {l : List IpEvolvedEv} {h : List IpEv}
    {st : IpEvolvedState} {q' : Whole.State} {ev : Whole.Ev}
    (atSt : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (hStep : Whole.StepAnyIds4 (hostOf c e4 e6 st.groups4 st.groups6) ipChoices st.q ev q')
    (hNr : ¬ ev.Reconfig)
    (quiet : ¬ ev.SetsHost := by not_sets_host)
    (stays : st.after ev q' = { st with q := q' } := by rfl) :
    Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀)
      (l ++ [.normal ev]) { st with q := q' } :=
  .snoc atSt.runs (IpEvolvedStep.any_stays quiet q' hNr (anyIds4_iff.2 (by
    change Whole.StepAnyIds4 (st.hostConfig c₀) ipChoices st.q ev q'
    rw [atSt.hostConfig_eq]; exact hStep)) stays)

theorem IpNativeEvolvedAt.snoc_normal
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState im} {l : List IpEvolvedEv} {h : List IpEv}
    {st : IpEvolvedState} {q' : Whole.State} {ev : Whole.Ev}
    (atSt : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (hStep : Whole.Step (hostOf c e4 e6 st.groups4 st.groups6) ipChoices st.q ev q')
    (hNr : ¬ ev.Reconfig)
    (quiet : ¬ ev.SetsHost := by not_sets_host)
    (stays : st.after ev q' = { st with q := q' } := by rfl) :
    Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀)
      (l ++ [.normal ev]) { st with q := q' } :=
  atSt.snoc_any (.of_step hStep) hNr quiet stays

/-- Every active reassembly slot's deadline is at least `s.reasm.earliest` (below `U64.max`). -/
theorem ipNativeEvolvedInv_earliest_le_first_timeout
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState im} {q : Whole.State}
    (hinv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q) :
    ∀ kr ∈ q.reasm,
      s.reasm.earliest.val ≤ kr.2.deadline ∧
      s.reasm.earliest.val < U64.max := by
  obtain ⟨_, table⟩ := hinv.reasm
  exact table.earliest_le

end NativeOrdinaryAndAdmitted

#print axioms ipNativeEvolvedInv_earliest_le_first_timeout
end StackGlue.Poll
