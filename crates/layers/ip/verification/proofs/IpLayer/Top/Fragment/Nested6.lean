import IpLayer.Top.Fragment.Arrive6Refuses
import IpLayer.Top.Fragment.Arrive6Shows
import IpLayer.Top.Fragment.HeldTurn6
import IpLayer.Top.Routed.Event6

/-! # A packet put together from fragments that is a fragment itself

It goes on as the same fragment does that comes from the link (`Fragment6.nested`): each step is the same, taken from
the rules' state with its reassembly still held. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerV6 IpLayerAcceptance.Runs
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {c₀ : Config} {h : Hosted} {now : U64} {address : TakenAddress} {k : Key} {r : Reassembly}
  {stx sty st' : IpEvolvedState} {full : List UInt8} {group : Bool}

/-- The event `ev'` with the reassembly held does what `ev` does without it. -/
private theorem HeldAt.instead (held : HeldAt k r stx sty) {ev ev' : Whole.Ev} (silent : ¬ ev'.OwnArm)
    (ordinary : ¬ ev.Reconfig ∧ ¬ ev'.Reconfig) (plain : hasTakenRule ev = false ∧ hasTakenRule ev' = false)
    (untimed : endsReasm4 ev' = false) (datagram : arrivingDatagram ev' = arrivingDatagram ev)
    (time : ipNativeRoutedTime c₀ (.evolved (.normal ev')) = ipNativeRoutedTime c₀ (.evolved (.normal ev)))
    (instead : ∀ cfg q', Whole.Step cfg ipChoices sty.q ev q' → Whole.Step cfg ipChoices stx.q ev' q')
    (reason : Reasoned6 c₀ stx (routedEv ev' now address none))
    (step : ReasonedStep c₀ sty (routedEv ev now address none) st')
    (reads : ev.readsIds4 = false := by rfl)
    (stays : ∀ (st : IpEvolvedState) q, st.after ev q = { st with q } ∧ st.after ev' q = { st with q } := by
      exact fun _ _ => ⟨rfl, rfl⟩) :
    ReasonedStep c₀ stx (routedEv ev' now address none) st' := by
  obtain ⟨moved, -, goes⟩ := step
  have state := held.held.state_eq
  have same := held.same
  refine ⟨?_, reason, ?_⟩
  · unfold routedEv at moved ⊢
    split at moved
    · rename_i taken
      rw [ite_eq_left taken]
      obtain ⟨⟨_, _, clock, takes, _, _, q', went, rfl⟩, -⟩ := moved
      rw [(stays _ _).1]
      refine ⟨⟨(absurd · silent), ordinary.2, ?_, ?_, nofun, nofun, q', ?_, ?_⟩, IpEvolvedEv.noEnd4 untimed⟩
      · rw [state]; exact clock.imp_right time.trans
      · rw [same, state, datagram]; exact { takes with }
      · have went := instead _ _ ((went.plain plain.1).silentStep ordinary.1 reads)
        rw [same, state] at went ⊢
        exact .of_taken (takenStep_of_plain plain.2 went)
      · rw [(stays _ _).2, same]
    · rename_i free
      rw [ite_eq_right free]
      obtain ⟨⟨⟨_, q', went, rfl⟩, -⟩, -⟩ := moved
      have went := instead _ _ (takenStep_plain plain.1 ((went.silentHost reads).taken ordinary.1))
      have moved := IpEvolvedStep.normal (c₀ := c₀) (st := stx) silent q' ordinary.2 (by
        rw [same, state] at went ⊢; exact went)
      rw [(stays _ _).2, same] at moved
      rw [(stays _ _).1, same]
      exact ⟨moved, IpEvolvedEv.noEnd4 untimed⟩
  · intro ev₁ address₁ rule more owed f inside
    rw [routedEv_reads] at rule
    cases rule
    obtain ⟨at_, clock, hop⟩ := goes ev _ (routedEv_reads _) more (by rw [owed, state]) f inside
    rw [(routedEv_shows _ _ _ _).2.2.2.2, ← time, ← (routedEv_shows ev' now address none).2.2.2.2] at clock
    rw [same, state]
    simp only [routedEv_seen] at hop ⊢
    exact ⟨at_, clock.imp_left fun same => ⟨same.1, untimed⟩, hop⟩

/-- **A packet put together that is a fragment itself goes on as that fragment does.** -/
theorem Fragment6.nested {s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {a : fictionet_core.layer.Arrival RfcFormIpReading.IpLayerUp fictionet_interface_packets.Taken}
    {es : List IpNativeRoutedEv} {i : Ids4} (post : Fragment6 mem c₀ h now full group sty i a s' es st')
    (held : HeldAt k r stx sty)
    (done : Completes6 k r full group) (short : limit6 full < 2 ^ 32) :
    ∃ es', Turned6 mem c₀ h now (sty.takenFor6 c₀ now full) stx i a s' es' st' := by
  cases post with
  | @dropped _ before _ ev first quiet kind drop left =>
    obtain ⟨stx0, ran, held0⟩ := held.run first quiet
    cases kind
    refine ⟨_, [], _, stx, i, rfl, .nil, List.forall_mem_nil _, .inr (.inl ⟨rfl, left, before, stx0,
      .completeReasm6 k full group .none, none, rfl, ran, quiet, trivial, ?_, ?_⟩)⟩
    · rw [(routedEv_shows _ _ _ _).2.2.1]; rfl
    · refine held0.instead (ev := .recv6 full group .none) (by not_sets_host) ⟨id, id⟩ ⟨rfl, rfl⟩ rfl rfl rfl
        (fun cfg q' step => ?_) ?_ drop
      · obtain ⟨⟨silent, no_echo, why⟩ | ⟨-, -, long⟩, rfl⟩ := step
        · exact done.dropped held0.held silent no_echo why
        · omega
      · have reason := drop.2.1
        unfold Reasoned6 at reason ⊢
        rw [routedEv_reads] at reason ⊢
        simp only [routedEv_seen] at reason ⊢
        rw [show released stx0.q k = _ from held0.held.released, held0.same, held0.held.state_eq]
        exact reason
  | @kept _ _ before es st0 st1 _ position field _ first quiet keep rest =>
    obtain ⟨stx0, ran, held0⟩ := held.run first quiet
    obtain ⟨turns, after, st2, i2, rfl, more, each, last⟩ := rest
    have kept := held0.instead (ev := .frag6 now.val full group position field)
      (ev' := .completeReasmFrag6 now.val k full group position field) (by not_sets_host) ⟨id, id⟩ ⟨rfl, rfl⟩ rfl rfl rfl
      (fun cfg q' step => done.kept held0.held step) (by
        have reason := keep.2.1
        unfold Reasoned6 at reason ⊢
        rw [routedEv_reads] at reason ⊢
        simp only [routedEv_seen, Told6] at reason ⊢
        rw [show released stx0.q k = _ from held0.held.released, held0.same, held0.held.state_eq]
        exact reason) keep
    refine ⟨_, before ++ routedEv (.completeReasmFrag6 now.val k full group position field) now
      (sty.takenFor6 c₀ now full) none :: turns, after, st2, i2, rfl, ?_, fun e inside => ?_, last⟩
    · simpa using (ran.snoc kept (routedEv_ids kept.1 (.inl rfl))).append more
    · rcases List.mem_append.mp inside with inside | inside
      · exact .inl (quiet e inside)
      · rcases List.mem_cons.mp inside with rfl | inside
        · exact .inr ⟨k, full, group, position, field, rfl⟩
        · exact each e inside

end IpLayerTop
