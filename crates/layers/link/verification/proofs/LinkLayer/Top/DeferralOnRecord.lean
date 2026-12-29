import LinkLayer.Lemmas.Progress.Encode
import LinkLayer.Top.Ahead
import LinkLayer.Top.Form.PacketsUp
import LinkLayer.Top.FrameOffered

/-! # The record holds a "later" of the device

The device refused the frame that the link offered, and the link was not told. Its log may take the device's "later" at
the link's time all the same (`record_deferral`): the link still meets the rules by that log, and by what is on record
nothing is overdue at the next time. No anycast address was asked for. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerDisabledV6Eth

set_option autoImplicit false

namespace LinkLayerForm

variable {lm : _root_.Link.Calls.LinkMemory}

variable {c₀ : _root_.Link.Calls.Config} {s : lm.State} {l : List LinkConfigEv} {h : LinkCrossed}

/-- A link that has no anycast address holds no advertisement for one. -/
private theorem no_anycast_held {cs : LinkConfigState} (body : LinkConfigRelBody c₀ s l h cs) (none_ : NoAnycast l) :
    ∀ out ∈ owedNds (ringElems s.owed.val s.owed_start.val s.owed_len.val 8), out.anycast_at = .Never := by
  obtain ⟨_, _, -, -, rows⟩ := body.inv.owed_nd_rel
  intro out owed
  obtain ⟨sol, -, row⟩ := LinkLayerProgress.forall₂_mem_left rows owed
  have not_ : ndNaAnycastOf cs.state.nd.own sol = false :=
    List.any_eq_false.mpr fun o member => by simp [none_.own body.runs o member]
  simpa [not_] using row.anycast_at_ok

/-- The link `s` with a deferral at its time on its log: it meets the rules by that log, what was in time stays so, and
nothing on record is overdue at the next time. -/
structure DeferralOnRecord (Rel : lm.State → List LinkConfigEv → LinkCrossed → Prop) (c₀ : _root_.Link.Calls.Config)
    (s : lm.State) (l : List LinkConfigEv) (h : LinkCrossed) (now : U64) : Prop where
  rel : Rel s (l ++ [.normal (.deferred s.now.val)]) (h ++ [.deferred (Machines.callTime now)])
  onTime : Machines.Calls.OnTime (linkConfigRfc c₀) l [.normal (.deferred s.now.val)] s.now.val s.now.val
  ahead : AheadBy id c₀ (l ++ [.normal (.deferred s.now.val)]) (s.now.val + 1)

theorem LinkConfigRel.record_deferral (rel : LinkConfigRel c₀ s l h) (offered : FrameOffered s) (none_ : NoAnycast l)
    (now : U64) : DeferralOnRecord (LinkConfigRel c₀) c₀ s l h now := by
  obtain ⟨_, body⟩ := rel
  have mtu : 1280 ≤ s.device_mtu.val := body.inv.mtu_bounds.1.trans body.inv.mtu_bounds.2
  obtain ⟨_, after, onTime, next⟩ := body.deferral (offered.2.resolve_left (by omega)) rfl rfl le_rfl rfl body.solicit_at
    body.cap_fresh.1 id
    (fun src m missed => body.inv.record_deferral src m missed (no_anycast_held body none_)) now
  exact ⟨⟨_, after⟩, onTime, ahead_of_run after.runs next⟩

theorem DisabledV6EthConfigRel.record_deferral (rel : DisabledV6EthConfigRel c₀ s l h) (now : U64) :
    DeferralOnRecord (DisabledV6EthConfigRel c₀) c₀ s l h now := by
  obtain ⟨_, body⟩ := rel
  obtain ⟨_, after⟩ := body.deferral body.inv.record_deferral now
  have rel : DisabledV6EthConfigRel c₀ s _ _ := ⟨_, after⟩
  exact ⟨rel, rel.onTime _ _, rel.ahead.by_⟩

/-- The deferral is at its time. -/
theorem deferral_at (t : Nat) : (linkConfigRfc c₀).At t [.normal (.deferred t)] := by
  intro _ member _ time
  obtain rfl := List.mem_singleton.mp member
  exact Option.some.inj time.symm

/-- The rows of ARP stay on record. -/
theorem LinkArpRecord.deferral {t : Nat} {tail : LinkCrossed} (record : LinkArpRecord c₀ s l)
    (kept : Machines.Calls.Kept (linkConfigRfc c₀) _root_.Link.Calls.linkReading l h) (noFrame : ∀ w, .below w ∉ tail)
    (returned : Machines.Calls.Kept (linkConfigRfc c₀) _root_.Link.Calls.linkReading (l ++ [.normal (.deferred t)]) (h ++ tail)) :
    LinkArpRecord c₀ s (l ++ [.normal (.deferred t)]) :=
  arp_record_of_no_frame kept returned (fun _ member => ⟨_, List.mem_singleton.mp member⟩) noFrame (fun _ _ _ _ _ _ _ row => row)
    (fun _ _ _ _ asked row _ member _ at_ => asked (row _ member _ at_)) record

end LinkLayerForm
