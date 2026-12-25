import StackProofs.Top.Accept.NamedHeld
import StackProofs.Top.Glue.PollNetTraceReached

/-! # The rows of Link in date are pairs that the log names -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll

set_option autoImplicit false

namespace StackAccept

/-- The rows in date at the clock of Link hold pairs that the log names. -/
theorem row_named {R MB : Usize} {cfg : _root_.Link.Calls.Config} {mtu : U32} {link : StackDriven.LinkState}
    {l : List LinkConfigEv} {h : List PollLinkEv} (rel : configuredLinkLogRelForMedium cfg mtu .Ethernet True link l h)
    {row : fictionet_layer_link.Neighbour} (member : row ∈ LinkLearn.rows link) (live : LinkLearn.Live row link.now) :
    LinkLayerForm.Named l h (row.address.val, row.link.val) := by
  unfold configuredLinkLogRelForMedium at rel
  dsimp only at rel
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
  rcases reached.lower.lower with ⟨stage, soon, -, -⟩ | ⟨link, -, -⟩
  · have link := m.base.linkClock.at_target stage
    rw [m.base.linkRel, ethernet] at link
    refine StackAccept.row_named link (by rw [LinkLearn.rows, m.base.linkClock.atTarget_rows stage]; exact member)
      ⟨live.1, lt_of_le_of_lt ?_ live.2⟩
    rw [m.base.linkClock.atTarget_clock stage, clock, ← Machines.callNow_val]
    exact soon.trans (le_max_left ..)
  · rw [m.base.linkRel, ethernet] at link
    exact StackAccept.row_named link member ⟨live.1, lt_of_le_of_lt (by rw [clock]; exact le_max_right ..) live.2⟩

end StackAccept
