import StackProofs.Top.Control.AnyStart
import StackProofs.Top.Glue.PollDeadlineIp
import StackProofs.Top.Glue.PollNetTrace
import StackProofs.Top.Glue.PollNetTraceLinkIpv6

/-! # The record of IP behind any public calls

`public_calls_controlled`: after any sequence of public calls from the state the constructors made, every
event of IP's record is explained, its message goes by its own path, and what is said of an arrival holds of
it. `PublicReached.controlled` says so of any state that public calls reach, and what IP waits for there.
`PublicReached.ip_left`: every packet IP left alone is one the text lets it leave.

One event is not covered, and one of it in the record leaves the whole record without the conclusion: silence
about a packet that a reassembly makes, whose own headers lead to a Fragment header with an offset or more
fragments to come (`ReassembledWhole`). One with an atomic Fragment header is covered.

The other clause of `CoveredEvent` holds of every record of public calls: IP has an event about an IPv6 packet
only on a link with an MTU of 1280 or more (`ipv6_events_only_from_1280`). -/

open Aeneas.Std Result fictionet_layer_ip
open FictionetSpec.Ip.Host IpLayerHost IpLayerAcceptance.Runs
open IpLayerTop StackAccept
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

/-- No packet that a reassembly of the record made, and that ended in silence, is a fragment again. -/
def ReassembledWhole (c₀ : Config) (l : List IpNativeRoutedEv) : Prop :=
  ∀ e ∈ l, ∀ k full group, wholeEvent e = some (.completeReasm6 k full group .none) →
    ∀ position field, walked (hostOf c₀ [] [] [] []) full ≠ .fragment position field

/-- At a state that public calls reach, only `ReassembledWhole` is left of `CoveredEvent`. -/
theorem PublicReached.covered {p : PublicProfile} {state : p.State} {m : PublicModel p}
    (reached : PublicReached p state m) (whole : ReassembledWhole m.base.ipCfg m.ipLog) :
    ∀ e ∈ m.ipLog, CoveredEvent m.base.ipCfg e :=
  fun e logged ev p known _ =>
    { room := by
        rintro group rfl small
        exact absurd (ipv6_events_only_from_1280 reached logged known rfl) (Nat.not_le.mpr small)
      whole := by
        rintro k group rfl
        exact whole e logged k p group known }

/-- `IpNativeUnifiedRel.controlled` at a state that public calls reach. -/
theorem PublicReached.controlled {p : PublicProfile} {state : p.State} {m : PublicModel p}
    (reached : PublicReached p state m) (whole : ReassembledWhole m.base.ipCfg m.ipLog) :
    ∃ st, ControlRun m.base.ipCfg (ipEvolvedStart m.base.ipCfg [] [] [] publicInitialSix m.base.ipStart) m.ipLog st ∧
      ∀ f more t wake, st.q.owed = f :: more →
        Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wake (ipMem p.R p.MB)
          state.ifaceState.stack.ip = ok wake →
        t < wake → PutOff state.ifaceState.stack.ip t f.nextHop ∨ PutOffUnnamed state.ifaceState.stack.ip :=
  reached.ipRel.1.controlled (reached.covered whole)

/-- Every packet IP left alone is one the text lets it leave, at a state that public calls reach. -/
theorem PublicReached.ip_left {p : PublicProfile} {state : p.State} {m : PublicModel p}
    (reached : PublicReached p state m) (whole : ReassembledWhole m.base.ipCfg m.ipLog) :
    LeftOnly (ipNativeRoutedRfc m.base.ipCfg [] [] [] publicInitialSix) RfcFormIpReading.ipReading
      (IpBusy m.base.ipCfg (ipEvolvedStart m.base.ipCfg [] [] [] publicInitialSix fun _ => True))
      m.ipLog m.ipEvents := by
  intro before b after same
  obtain ⟨done, later, log, kept, control, busy⟩ := reached.ipRel.1.left_only (reached.covered whole) before b after same
  exact ⟨done, later, log, kept, control, busy.any_start⟩

/-- **The record of IP is explained after any public calls.** The record is the one
`public_net_trace_correspondence` gives. -/
theorem public_calls_controlled (p : PublicProfile) {initial final : p.State}
    (start : PublicNetStart p initial) (calls : PublicTrace p initial final) :
    ∃ initialModel finalModel events,
      p.InitialModel start initialModel ∧ PublicReplay p calls initialModel finalModel events ∧
      PublicReached p final finalModel ∧
      (ReassembledWhole finalModel.base.ipCfg finalModel.ipLog → ∃ st,
        ControlRun finalModel.base.ipCfg
          (ipEvolvedStart finalModel.base.ipCfg [] [] [] publicInitialSix finalModel.base.ipStart)
          finalModel.ipLog st) := by
  obtain ⟨initialModel, finalModel, events, _, _, made, -, replay, reached, -⟩ :=
    public_net_trace_correspondence p start calls
  exact ⟨initialModel, finalModel, events, made, replay, reached,
    fun whole => (reached.controlled whole).imp fun _ => And.left⟩

end StackGlue.Poll
