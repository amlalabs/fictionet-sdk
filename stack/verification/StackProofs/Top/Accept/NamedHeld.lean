import LinkLayer.Top.Named
import StackProofs.Acceptance.NextHop
import StackProofs.Top.Accept.RunFrames
import StackProofs.Top.Accept.SettingsOnlyAsked
import StackProofs.Top.Accept.SettingsTold

/-! # The ledger has all that Link was told

Link learns a hardware address from a call of the program or from an ARP frame that came (`LinkLayerForm.Named`).
`NamedHeld` says the ledger has the calls and the frames between two calls. Inside a call it has the frames with those
the call read (`NamedHeld.came_inside`), and each pair named (`NamedHeld.inside`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open LinkLayerForm

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll StackAcceptJoin PublicObservation

variable {p : PublicProfile}

/-- The ledger has every pair the program taught Link, and every frame that Link took. -/
structure NamedHeld (m : PublicModel p) (g : Program) : Prop where
  taught : ∀ address mac clock, .directLearn4 address mac clock ∈ m.linkLog → (address.val, mac.val) ∈ g.named
  came : ∀ frame, .below frame ∈ m.linkEvents → frame.bytes.val ∈ g.got.map Prod.snd

variable {before after : p.State} {call : PublicCall p before after} {m next inside : PublicModel p}
  {seen part : List (PublicObservation p)} {entries : List (PublicDeviceEntry p.D)} {calls : List (PublicDeviceCall p.D)}
  {g told : Program} {shown : Step}

/-- **A frame Link took by the end of a first part of the call** came before the call or in it. -/
theorem NamedHeld.came_inside (held : NamedHeld m g) (ordered : call.Ordered m next seen entries calls)
    (ran : RunStepOf call shown) (limit : g.limit = before.ifaceState.stack.link.receive_limit) (first : part <+: seen)
    (follows : m.Follows part inside) {frame} (there : .below frame ∈ inside.linkEvents) :
    frame.bytes.val ∈ g.got.map Prod.snd ++ shown.read := by
  rcases List.mem_append.mp (follows.linkEvents ▸ there) with old | new
  · exact List.mem_append_left _ (held.came frame old)
  · have passed : Passed.came frame.bytes.val ∈ framesPassed (links seen) :=
      List.mem_filterMap.mpr ⟨_, (first.filterMap _).subset new, rfl⟩
    rw [show framesPassed (links seen) = _ from run_frames ordered limit ran []] at passed
    grind

/-- **A pair named by the end of a first part of the call** is one the call taught, or one the ledger has with the
frames read. -/
theorem NamedHeld.inside (held : NamedHeld m g) (ordered : call.Ordered m next seen entries calls)
    (low : call.LowerShown seen) (ran : RunStepOf call shown)
    (limit : g.limit = before.ifaceState.stack.link.receive_limit) (first : part <+: seen)
    (follows : m.Follows part inside) {pair : Nat × List U8} (named : Named inside.linkLog inside.linkEvents pair) :
    (∃ a mac, shown.call = .learn4 a mac ∧ pair = (a.val, mac.val)) ∨
      pair ∈ g.named ++ (g.got.map Prod.snd ++ shown.read).filterMap claims := by
  rcases named with ⟨address, mac, clock, there, rfl⟩ | ⟨frame, there, claimed⟩
  · rcases List.mem_append.mp (follows.linkLog ▸ there) with old | new
    · exact .inr (List.mem_append_left _ (held.taught _ _ _ old))
    · exact .inl ⟨address, mac, ran.shown.said.trans
        ((link_setting_asked low _ ((first.filterMap _).subset new)).2 _ _ _ rfl), rfl⟩
  · exact .inr (List.mem_append_right _ (List.mem_filterMap.mpr
      ⟨_, held.came_inside ordered ran limit first follows there, claimed⟩))

/-- After the call the ledger has it all again. -/
theorem NamedHeld.step {o : Offsets} {s : Settings} (held : NamedHeld m g)
    (ordered : call.Ordered m next seen entries calls) (low : call.LowerShown seen) (ran : RunStepOf call shown)
    (limit : g.limit = before.ifaceState.stack.link.receive_limit) {r more : Records}
    (tells : Tells o s r more g told shown) {r' more' : Records} {tcpNow : Nat} :
    NamedHeld next (told.after o s shown r' more' tcpNow) := by
  have follows := ordered.valid.follows
  have sameNamed := tells.named
  have sameGot := tells.got
  constructor
  · intro address mac clock there
    simp only [Program.after, sameNamed]
    rcases List.mem_append.mp (follows.linkLog ▸ there) with old | new
    · have := held.taught _ _ _ old
      split <;> simp [this]
    · simp [ran.shown.said.trans ((link_setting_asked low _ new).2 _ _ _ rfl)]
  · intro frame there
    have := held.came_inside ordered ran limit (List.prefix_refl _) follows there
    simpa [Program.after, sameGot] using this

#print axioms NamedHeld.inside
#print axioms NamedHeld.step

end StackAccept
