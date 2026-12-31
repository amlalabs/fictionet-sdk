import StackProofs.Top.Glue.PollPublicPollJoinIpLogRead
import StackProofs.Top.Glue.PollNativeUnifiedIpAdmitted
import IpLayer.Top.SendKeeps
import StackProofs.Lemmas.IpLessons

/-! Which owed messages the events of one call of IP send, read from its log. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open fictionet_layer_ip
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls IpLayerTop
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {im : IpMemory}

variable {now : U64} {ip after : StackDriven.IpState im} {l es : List IpNativeRoutedEv}

section Rel

variable {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128} {six₀ : StartSix}
  {ctor : Whole.State → Prop}

local notation "Base" => IpNativeUnifiedRel (im := im) c₀ e4₀ g4 g6 six₀ ctor
local notation "Rfc" => ipOwnClockRfc c₀ e4₀ g4 g6 six₀

variable {h more : List IpEv}

/-- Events between two points of IP's history that hand no unit down send no owed message. -/
theorem ipOwed_quiet {first last : StackDriven.IpState im} (here : Base first l h)
    (there : Base last (l ++ es) (h ++ more)) (quiet : (downs more).filterMap ipUnitFrame = []) :
    ipOwedOutputs es = [] :=
  (IpLogShows.of_kept here.kept there.kept).no_unit quiet

/-- Events between two points of IP's history that hand nothing down and are no call that sets something are a turn's or an
arrival's. -/
theorem ipOnTurn {first last : StackDriven.IpState im} (here : Base first l h)
    (there : Base last (l ++ es) (h ++ more)) (quiet : packetsDown more = [] ∧ setsHostCalls more = []) : ipOffTurn es = [] :=
  (IpLogShows.of_kept here.kept there.kept).on_turn quiet

/-- The clock of the events of `emit` is the one the host has after its tick. -/
theorem ip_emit_clock (here : Base ip l h) {out written : Slice U8}
    (run : (ipTakes im).LayerInst.emit ip now out = ok (after, written)) : after.host.now.val = (Rfc).clock l now := by
  obtain ⟨_, _, _, _, _, _, atSt⟩ := here
  refine (emit_keeps run).1.trans ?_
  change _ = max (callTime now) ((Rfc).latest l)
  rw [← atSt.now_eq]
  exact max_comm _ _

end Rel

end StackGlue.Poll
