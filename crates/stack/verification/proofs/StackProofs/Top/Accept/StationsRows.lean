import StackProofs.Top.Accept.NamedHeld
import StackProofs.Top.Glue.PollNetTraceReached

/-! # The rows of Link in date are pairs that the log names -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll
open LinkLayerForm (LinkConfigEv)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackAccept

/-- The rows in date at the clock of Link hold pairs that the log names. -/
theorem row_named {cfg : _root_.Link.Calls.Config} {mtu : U32} {link : lm.State}
    {l : List LinkConfigEv} {h : List PollLinkEv} (rel : configuredLinkLogRelForMedium cfg mtu .Ethernet True link l h)
    {row : fictionet_layer_link.Neighbour} (member : row ∈ LinkLearn.rows link) (live : LinkLearn.Live row link.now) :
    LinkLayerForm.Named l h (row.address.val, row.link.val) := by
  simp only [configuredLinkLogRelForMedium] at rel
  split at rel
  · exact LinkLayerForm.LinkConfigRel.row_named rel.1 member live
  · exact LinkLayerForm.DisabledV6EthConfigRel.row_named rel.1 member live

/-- Between its calls a stack can be behind the clock of its log: then the rows in date at both clocks do. -/
theorem _root_.StackGlue.Poll.PublicReached.row_named {p : PublicProfile} {state : p.State} {m : PublicModel p}
    (reached : PublicReached p state m) (ethernet : m.base.medium = .Ethernet) {row : fictionet_layer_link.Neighbour}
    (member : row ∈ LinkLearn.rows state.ifaceState.stack.link)
    (live : LinkLearn.Live row (LinkEffect.advancedNow state.ifaceState.stack.link.now state.ifaceState.stack.last_now)) :
    LinkLayerForm.Named m.linkLog m.linkEvents (row.address.val, row.link.val) := by
  have clock := LinkEffect.advancedNow_val state.ifaceState.stack.link.now state.ifaceState.stack.last_now
  have named {link : p.link.State} (at_ : m.base.link.Rel₁ link m.linkLog m.linkEvents)
      (member : row ∈ LinkLearn.rows link) (live : LinkLearn.Live row link.now) :=
    StackAccept.row_named (by rwa [m.base.linkRel, ethernet] at at_) member live
  rcases reached.lower.lower with ⟨stage, soon, -, -⟩ | ⟨link, -, -⟩
  · refine named (m.base.linkClock.at_target stage) (by
      simpa only [LinkLearn.rows, _root_.Link.Calls.LinkMemory.rows, m.base.linkClock.atTarget_rows stage] using member)
      ⟨live.1, lt_of_le_of_lt ?_ live.2⟩
    rw [m.base.linkClock.atTarget_clock stage, clock, ← Machines.callNow_val]
    exact soon.trans (le_max_left ..)
  · exact named link member ⟨live.1, lt_of_le_of_lt (by rw [clock]; exact le_max_right ..) live.2⟩

end StackAccept
