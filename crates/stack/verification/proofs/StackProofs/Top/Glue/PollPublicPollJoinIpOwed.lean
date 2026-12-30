import StackProofs.Top.Glue.PollPublicPollJoinIpLogRead
import StackProofs.Top.Glue.PollNativeUnifiedIpAdmitted
import StackProofs.Top.Glue.PollEgressIpClockLeaves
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
  have same := atSt.now_eq
  change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.emit (ipMem im) ip now out = _ at run
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.emit at run
  obtain ⟨⟨_, moved⟩, ticked, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  iterate 2 obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
  rw [← (Library.ok_pair_inj run).1]
  change moved.now.val = max (callTime now) ((Rfc).latest l)
  rw [← same]
  unfold Host.tick at ticked
  rw [Machines.call_time_eq, Std.bind_ok] at ticked
  have cut : (Machines.callNow now).val = callTime now := Machines.callNow_val now
  split at ticked
  · rename_i later
    rw [← (Library.ok_pair_inj ticked).2]
    have later : ip.host.now.val < (Machines.callNow now).val := later
    change (Machines.callNow now).val = _
    omega
  · rename_i early
    rw [← (Library.ok_pair_inj ticked).2]
    have early : ¬ ip.host.now.val < (Machines.callNow now).val := early
    omega

end Rel

end StackGlue.Poll
