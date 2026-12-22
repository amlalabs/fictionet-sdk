module
public import LayerJoin.ChainIngress
import all FictionetCore.Groups.layer_Chain_Insts_Fictionet_coreLayerLayer_deferred
import all FictionetCore.Groups.layer_Chain_Insts_Fictionet_coreLayerLayer_emit
import all FictionetCore.Groups.layer_Chain_Insts_Fictionet_coreLayerLayer_header
import all FictionetCore.Groups.layer_Chain_Insts_Fictionet_coreLayerLayer_prepare
import all FictionetCore.Groups.layer_Chain_Insts_Fictionet_coreLayerLayer_unblocked
import all FictionetCore.Groups.layer_Chain_Insts_Fictionet_coreLayerLayer_unsent
import all FictionetCore.Groups.layer_Chain_Insts_Fictionet_coreLayerLayer_wake
import all FictionetCore.Groups.layer_Chain_Insts_Fictionet_coreLayerLayer_want
import all FictionetCore.Groups.layer_Chain_Insts_Fictionet_coreLayerLayer_wrap
import all FictionetCore.Groups.layer_Chain_Insts_Fictionet_coreLayerTakes_arrive
import all FictionetCore.Groups.layer_Chain_Insts_Fictionet_coreLayerTakes_pull
import all FictionetCore.Groups.layer_Chain_Insts_Fictionet_coreLayerTakes_refused
import all FictionetCore.Groups.layer_Layer_deferred_for_default
import all FictionetCore.Groups.layer_Layer_lower_progress_default
import all FictionetCore.Groups.layer_Layer_want_retry_default
import all FictionetCore.Groups.layer_arrive_through
import all FictionetCore.Groups.layer_deferred_through
import all FictionetCore.Groups.layer_emit_through
import all FictionetCore.Groups.layer_header_through
import all FictionetCore.Groups.layer_prepare_lower
import all FictionetCore.Groups.layer_prepare_through
import all FictionetCore.Groups.layer_pull_through
import all FictionetCore.Groups.layer_pulled_up
import all FictionetCore.Groups.layer_unsent_through
import all FictionetCore.Groups.layer_up_through
import all FictionetCore.Groups.layer_wrap_through
@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_core

namespace Machines
namespace Calls

section Chain

set_option linter.unusedSimpArgs false

variable {L U Bl Ab Ab' Rq Rq' Rd Rf Ur Ur' Q A Q' A' N KL KU : Type}

variable {lo : layer.Takes L Bl Ab Rf Ur Rq Rd N KL} {up : layer.Takes U Ab Ab' Ur Ur' Rq' Rq N KU}
  {api₁ : Api L Q A} {api₂ : Api U Q' A'} {b₁ b₂ : Nat} {back : Rf → Bl → Prop}
  {backM : Ur → Ab → Prop} {backU : Ur' → Ab' → Prop}
  {I₁ : L → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop}
  {I₂ : U → List (Ev Ab Ab' Rq' Ur' Rq Ur Q' A' N) → Prop}
  {szU : Rq' → Nat → Prop} {szM : Rq → Nat → Prop} {szD : Rd → Nat → Prop} {okT : U64 → Prop}
  {dL : L → U64 → Prop} {dU : U → U64 → Prop} {okL : Bl → Prop} {okU : Ab → Prop}

variable {Lesson : Type} {tells : layer.Told L Lesson} {learns : layer.Learns U Lesson}

variable {valid : Lesson → Prop}

theorem chain_header (hl : Lawful lo api₁ b₁ back backM I₁ szM szD okT dL okL)
    (hu : Lawful up api₂ b₂ backM backU I₂ szU szM okT dU okU)
    (hpu : PadsNothing up (fun t => ∃ h, I₂ t h))
    (hb : b₁ + b₂ ≤ Usize.max) {s : layer.Chain L U Rq' Rq N}
    {H : List (Ev Bl Ab' Rq' Ur' Rd Rf Q' A' N)} (rq : Rq') (inv : ChainInv lo up I₁ I₂ s H) :
    ∃ o prepared, (chainT up lo tells learns).LayerInst.header s rq = ok (o, prepared) ∧
      ChainInv lo up I₁ I₂ prepared H ∧
      (chainT up lo tells learns).LayerInst.header prepared rq = ok (o, prepared) ∧
      ChainHeader tells learns lo up b₁ b₂ I₁ I₂ szU szD okT prepared H rq o := by
  obtain ⟨h₁, h₂, i₁, i₂, lk, eb, ev, ed, eu, ea, eh, dk⟩ := inv
  obtain ⟨o₂, prepared₂, eh₂, ih₂, stable₂, k₂, n₂⟩ := hu.header rq i₂
  let afterUpper : layer.Chain L U Rq' Rq N := { s with upper := prepared₂ }
  have upperInv : ChainInv lo up I₁ I₂ afterUpper H :=
    ⟨h₁, h₂, i₁, ih₂, lk, eb, ev, ed, eu, ea, eh, dk⟩
  cases o₂ with
  | Later =>
    refine ⟨.Later, afterUpper, ?_, upperInv, ?_, (And.intro (fun hd h => by cases h) (fun f h => by cases h))⟩
    · simp [layer.Chain.Insts.Fictionet_coreLayerLayer.header, layer.header_through, afterUpper, eh₂]
    · simp [layer.Chain.Insts.Fictionet_coreLayerLayer.header, layer.header_through, afterUpper, stable₂]
  | Never f =>
    refine ⟨.Never f, afterUpper, ?_, upperInv, ?_, (And.intro (fun hd h => by cases h) ?_)⟩
    · simp [layer.Chain.Insts.Fictionet_coreLayerLayer.header, layer.header_through, afterUpper, eh₂]
    · simp [layer.Chain.Insts.Fictionet_coreLayerLayer.header, layer.header_through, afterUpper, stable₂]
    rintro f' ⟨⟩ now hok
    refine ⟨h₁, _, i₁, n₂ f rfl now hok, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp [dk.lower, dk.upper, dk.resolving, dk.failed, lk.up, lk.down, lk.failed, lk.waiting, eb, ev, ed, eu, ea, eh]
  | Now inner =>
    obtain ⟨bi, -, k₂, u₂⟩ := k₂ inner rfl
    have pi : inner.least.val ≤ inner.len.val := hpu _ _ _ _ ⟨h₂, i₂⟩ eh₂
    obtain ⟨o₁, prepared₁, eh₁, ih₁, stable₁, k₁, n₁⟩ := hl.header inner.requested i₁
    let afterBoth : layer.Chain L U Rq' Rq N := { s with lower := prepared₁, upper := prepared₂ }
    have bothInv : ChainInv lo up I₁ I₂ afterBoth H :=
      ⟨h₁, h₂, ih₁, ih₂, lk, eb, ev, ed, eu, ea, eh, dk⟩
    cases o₁ with
    | Later =>
      refine ⟨.Later, afterBoth, ?_, bothInv, ?_, (And.intro (fun hd h => by cases h) (fun f h => by cases h))⟩
      · simp [layer.Chain.Insts.Fictionet_coreLayerLayer.header, layer.header_through, afterBoth, eh₂, eh₁]
      · simp [layer.Chain.Insts.Fictionet_coreLayerLayer.header, layer.header_through, afterBoth, stable₂, stable₁]
    | Never f =>
      -- The upper layer translates the lower layer's refusal of its unit.
      obtain ⟨g, eg, j₂⟩ := u₂ f true
      change up.LayerInst.forward_prepared_refusal prepared₂ f inner.len = ok g at eg
      refine ⟨.Never g, afterBoth, ?_, bothInv, ?_, (And.intro (fun hd h => by cases h) ?_)⟩
      · simp [layer.Chain.Insts.Fictionet_coreLayerLayer.header, layer.header_through, afterBoth, eh₂, eh₁, eg]
      · simp [layer.Chain.Insts.Fictionet_coreLayerLayer.header, layer.header_through, afterBoth, stable₂, stable₁, eg]
      rintro f' ⟨⟩ now hok
      refine ⟨_, _, n₁ f rfl now hok, j₂ now hok, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals simp [dk.lower, dk.upper, dk.resolving, dk.failed, Item.asked, lk.up, lk.down, lk.failed, lk.waiting, eb, ev, ed, eu, ea, eh]
    | Now outer =>
      obtain ⟨bo, bol, k₁, u₁⟩ := k₁ outer rfl
      obtain ⟨il, eil, hil⟩ := usize_add (x := outer.len) (y := inner.least) (by omega)
      obtain ⟨len, el, hlen⟩ := usize_add (x := outer.len) (y := inner.len) (by omega)
      -- The chain's header, either way the least length goes.
      have main : ∀ hdC : layer.Header Rd,
          (chainT up lo tells learns).LayerInst.header s rq = ok (.Now hdC, afterBoth) →
          (chainT up lo tells learns).LayerInst.header afterBoth rq = ok (.Now hdC, afterBoth) →
          hdC.len = len →
          hdC.requested = outer.requested →
          (hdC.least = outer.least ∨
            (outer.least.val ≤ hdC.least.val ∧ hdC.least.val ≤ outer.len.val + inner.len.val)) →
          ∃ o prepared, (chainT up lo tells learns).LayerInst.header s rq = ok (o, prepared) ∧
            ChainInv lo up I₁ I₂ prepared H ∧
            (chainT up lo tells learns).LayerInst.header prepared rq = ok (o, prepared) ∧
            ChainHeader tells learns lo up b₁ b₂ I₁ I₂ szU szD okT prepared H rq o := by
        intro hdC ehC stable hlC hrC hleC
        refine ⟨.Now hdC, afterBoth, ehC, bothInv, stable, (And.intro ?_ (fun f h => by cases h))⟩
        rintro hd ⟨⟩
        have hlb : hdC.least.val ≤ b₁ + b₂ := by
          rcases hleC with e | ⟨-, e⟩
          · rw [e]; omega
          · omega
        refine ⟨by rw [hlC]; omega, hlb, fun now hok out hout hszU => ?_, fun f selected => ?_⟩
        · rw [hlC] at hout hszU ⊢
          simp only [Slice.length] at hout hszU
          have hol : outer.len.val ≤ out.length := by simp only [Slice.length]; omega
          obtain ⟨back', eix, hback⟩ := index_from out outer.len hol
          have hsz2 : szU rq ((out.drop outer.len).length - inner.len.val) := by
            have heq : (out.drop outer.len).length - inner.len.val = out.val.length - len.val := by
              simp only [Slice.length, Slice.getElem!_val_drop, List.length_drop]; omega
            rw [heq]; exact hszU
          obtain ⟨s₂, s1, ew₂, l2, d2, sd2, j₂⟩ := k₂ now hok (out.drop outer.len)
            (by simp only [Slice.length, Slice.getElem!_val_drop, List.length_drop]; omega) hsz2
          have hl1 : (back' s1).length = out.length := by
            simp only [Slice.length, hback, List.length_setSlice!]
          have hs1 : s1.val.length = out.val.length - outer.len.val := by
            have := l2; simp only [Slice.length, Slice.getElem!_val_drop, List.length_drop] at this
            exact this
          have hp1 : pad inner.least.val s1.val = s1.val := pad_of_le (by omega)
          have hsz1 : szM inner.requested ((back' s1).length - outer.len.val) := by
            rw [hp1] at sd2
            have heq : (back' s1).length - outer.len.val = s1.val.length := by
              rw [hl1]; simp only [Slice.length]; omega
            rw [heq]; exact sd2
          obtain ⟨s₁, out2, ew₁, l1, d1, sd1, j₁⟩ :=
            k₁ now hok (back' s1) (by rw [hl1]; exact hol) hsz1
          have hd1 : (back' s1).val.drop outer.len.val = s1.val := by
            rw [hback]; exact setSlice_drop _ _ _ hs1 hol
          have hunit : out.val.drop (outer.len.val + inner.len.val) =
              s1.val.drop inner.len.val := by
            rw [d2]; simp [List.drop_drop]
          have hl2 : out2.val.length = out.val.length := by
            have := l1; rw [hl1] at this; simpa [Slice.length] using this
          have hp2 : pad hdC.least.val out2.val = pad outer.least.val out2.val := by
            rcases hleC with e | ⟨e₁, e₂⟩
            · rw [e]
            · exact pad_eq_of (Or.inr ⟨e₁, by omega⟩)
          refine ⟨{ s with lower := s₁, upper := s₂ }, out2, ?_, ?_, ?_, ?_, _, _, j₁, j₂, ⟨?_, ?_, ?_, ?_⟩,
            ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · simp [layer.Chain.Insts.Fictionet_coreLayerLayer.wrap, layer.wrap_through, afterBoth, stable₂, stable₁,
              eix, ew₂, ew₁]
          · rw [l1, hl1]
          · simp only [hlen]
            rw [← List.drop_drop, d1, hd1, ← hunit]
          · rw [hrC, hp2]; exact sd1
          all_goals simp [dk.lower, dk.upper, dk.resolving, dk.failed, Item.asked, lk.up, lk.down, lk.failed, lk.waiting, eb, ev, ed, eu, ea, eh, hd1, hlen, hunit,
            hp1, hp2, hrC]
        · obtain ⟨g₁, eg₁, j₁⟩ := u₁ f false
          obtain ⟨g, eg, j₂⟩ := u₂ g₁ false
          refine ⟨g, by cases selected <;> exact chain_forward_refusal eg₁ eg, fun now hok => ⟨_, _, j₁ now hok, j₂ now hok,
            ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
          all_goals simp [dk.lower, dk.upper, dk.resolving, dk.failed, Item.asked, lk.up, lk.down, lk.failed, lk.waiting, eb, ev, ed, eu, ea, eh, hrC]
      by_cases c : outer.least.val < il.val
      · refine main { outer with len := len, least := il } ?_ ?_ rfl rfl
          (Or.inr ⟨by simp only; omega, by simp only; omega⟩)
        · simp [layer.Chain.Insts.Fictionet_coreLayerLayer.header, layer.header_through, afterBoth, eh₂, eh₁, eil, el, c]
        · simp [layer.Chain.Insts.Fictionet_coreLayerLayer.header, layer.header_through, afterBoth, stable₂, stable₁, eil, el, c]
      · refine main { outer with len := len } ?_ ?_ rfl rfl (Or.inl rfl)
        · simp [layer.Chain.Insts.Fictionet_coreLayerLayer.header, layer.header_through, afterBoth, eh₂, eh₁, eil, el, c]
        · simp [layer.Chain.Insts.Fictionet_coreLayerLayer.header, layer.header_through, afterBoth, stable₂, stable₁, eil, el, c]

theorem chain_want_of_header_decision {headerUp : Option (U → Prop)} (hl : Lawful lo api₁ b₁ back backM I₁ szM szD okT dL okL)
    (hu : Lawful up api₂ b₂ backM backU I₂ szU szM okT dU okU headerUp)
    (header : ∀ {u h} (rq : Rq'), I₂ u h →
      ∃ offer after, up.LayerInst.header u rq = ok (offer, after) ∧ I₂ after h)
    {s : layer.Chain L U Rq' Rq N}
    {H : List (Ev Bl Ab' Rq' Ur' Rd Rf Q' A' N)} (now : U64) (hok : okT now) (rq : Rq')
    (inv : ChainInv lo up I₁ I₂ s H) :
    ∃ s', (chainT up lo tells learns).LayerInst.want s now rq = ok s' ∧ ChainInv lo up I₁ I₂ s' H := by
  obtain ⟨h₁, h₂, i₁, i₂, lk, eb, ev, ed, eu, ea, eh, dk⟩ := inv
  obtain ⟨o₂, prepared₂, eh₂, ih₂⟩ := header rq i₂
  cases o₂ with
  | Later =>
    obtain ⟨s₂, ew, j₂⟩ := hu.want now hok rq ih₂
    exact ⟨{ s with upper := s₂ }, by
      simp [layer.Chain.Insts.Fictionet_coreLayerLayer.want, eh₂, ew], h₁, h₂, i₁, j₂, lk, eb, ev,
      ed, eu, ea, eh, dk⟩
  | Never f =>
    exact ⟨{ s with upper := prepared₂ }, by simp [layer.Chain.Insts.Fictionet_coreLayerLayer.want, eh₂], h₁, h₂, i₁, ih₂, lk,
      eb, ev, ed, eu, ea, eh, dk⟩
  | Now inner =>
    obtain ⟨s₁, ew, j₁⟩ := hl.want now hok inner.requested i₁
    exact ⟨{ s with lower := s₁, upper := prepared₂ }, by
      simp [layer.Chain.Insts.Fictionet_coreLayerLayer.want, eh₂, ew], h₁, h₂, j₁, ih₂, lk, eb, ev,
      ed, eu, ea, eh, dk⟩

theorem chain_want (hl : Lawful lo api₁ b₁ back backM I₁ szM szD okT dL okL)
    (hu : Lawful up api₂ b₂ backM backU I₂ szU szM okT dU okU)
    {s : layer.Chain L U Rq' Rq N}
    {H : List (Ev Bl Ab' Rq' Ur' Rd Rf Q' A' N)} (now : U64) (hok : okT now) (rq : Rq')
    (inv : ChainInv lo up I₁ I₂ s H) :
    ∃ s', (chainT up lo tells learns).LayerInst.want s now rq = ok s' ∧ ChainInv lo up I₁ I₂ s' H :=
  chain_want_of_header_decision hl hu
    (fun rq related =>
      let ⟨offer, after, ran, live, _⟩ := hu.header rq related
      ⟨offer, after, ran, live⟩) now hok rq inv

theorem chain_wake {headerLo : Option (L → Prop)} {headerUp : Option (U → Prop)} (hl : Lawful lo api₁ b₁ back backM I₁ szM szD okT dL okL headerLo)
    (hu : Lawful up api₂ b₂ backM backU I₂ szU szM okT dU okU headerUp)
    {s : layer.Chain L U Rq' Rq N}
    {H : List (Ev Bl Ab' Rq' Ur' Rd Rf Q' A' N)} (inv : ChainInv lo up I₁ I₂ s H) :
    ∃ w, (chainT up lo tells learns).LayerInst.wake s = ok w := by
  obtain ⟨h₁, h₂, i₁, i₂, -⟩ := inv
  obtain ⟨w₁, e₁⟩ := hl.wake i₁
  obtain ⟨w₂, e₂⟩ := hu.wake i₂
  by_cases c : w₁.val < w₂.val
  · exact ⟨w₁, by simp [layer.Chain.Insts.Fictionet_coreLayerLayer.wake, e₁, e₂, c]⟩
  · exact ⟨w₂, by simp [layer.Chain.Insts.Fictionet_coreLayerLayer.wake, e₁, e₂, c]⟩

/-- **The frame of `ChainInv` for deferrals.** When the chain's parts log
deferrals at `now`, each only when it deferred inside (`GrownOnly`), the
chain logs them too, only then, and what crossed the chain and its parts
stays linked as before: only deferrals were added, and every part's
deferral is in the chain's. -/
theorem chain_grown {X P₁ P₂ : Prop} {now : Nat} {H : List (Ev Bl Ab' Rq' Ur' Rd Rf Q' A' N)}
    {h₁ h₁' : List (Ev Bl Ab Rq Ur Rd Rf Q A N)} {h₂ h₂' : List (Ev Ab Ab' Rq' Ur' Rq Ur Q' A' N)}
    (g₁ : GrownOnly P₁ now h₁ h₁') (g₂ : GrownOnly P₂ now h₂ h₂') (lk : Linked h₁ h₂)
    (eb : belows H = belows h₁) (ev : came H = came h₁) (ed : downs H = downs h₁)
    (eu : outs H = ups h₂) (ea : aboves H = aboves h₂) (eh : losts H = [] ∨ X)
    (dk : KeepsDeferrals h₁ h₂ H) :
    ∃ H', GrownOnly (P₁ ∨ P₂) now H H' ∧ Linked h₁' h₂' ∧
      belows H' = belows h₁' ∧ came H' = came h₁' ∧ downs H' = downs h₁' ∧
      outs H' = ups h₂' ∧ aboves H' = aboves h₂' ∧ (losts H' = [] ∨ X) ∧
      KeepsDeferrals h₁' h₂' H' := by
  obtain ⟨H', gH, dl', du'⟩ := g₁.join g₂ dk.lower dk.upper
  have g₁ := g₁.grown
  have g₂ := g₂.grown
  have gH' := gH.grown
  refine ⟨H', gH, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ⟨dl', du', ?_, ?_⟩⟩
  · rw [g₁.ups_eq, g₂.came_eq]; exact lk.up
  · rw [g₁.aboves_eq, g₂.downs_eq]; exact lk.down
  · rw [g₁.failedUps_eq, g₂.faileds_eq]; exact lk.failed
  · rw [g₂.waitings_eq, g₁.resolvings_eq]; exact lk.waiting
  · rw [gH'.belows_eq, g₁.belows_eq]; exact eb
  · rw [gH'.came_eq, g₁.came_eq]; exact ev
  · rw [gH'.downs_eq, g₁.downs_eq]; exact ed
  · rw [gH'.outs_eq, g₂.ups_eq]; exact eu
  · rw [gH'.aboves_eq, g₂.aboves_eq]; exact ea
  · rw [gH'.losts_eq]; exact eh
  · rw [gH'.resolvings_eq, g₁.resolvings_eq, g₂.resolvings_eq]; exact dk.resolving
  · rw [gH'.failedUps_eq, g₂.failedUps_eq]; exact dk.failed

/-- Record an emitted upper unit and its wrapped frame from the exact
component histories. The history step does not require another prepare
of the lower component. -/
theorem chain_record_forwarded_unit
    {s : layer.Chain L U Rq' Rq N}
    {h₁ : List (Ev Bl Ab Rq Ur Rd Rf Q A N)}
    {h₂ : List (Ev Ab Ab' Rq' Ur' Rq Ur Q' A' N)}
    {H : List (Ev Bl Ab' Rq' Ur' Rd Rf Q' A' N)}
    (request : Rq) (payload : List U8) (device : Rd) (frame : List U8)
    (linked : Linked h₁ h₂)
    (below : belows H = belows h₁) (cameEq : came H = came h₁) (down : downs H = downs h₁)
    (out : outs H = ups h₂) (above : aboves H = aboves h₂)
    (lost : losts H = [] ∨
      ((∃ t now b t', lo.arrive t now b = ok (.Held, t')) ∧
       (∃ t now b y t', up.arrive t now b = ok (.Up y, t'))))
    (deferrals : KeepsDeferrals h₁ h₂ H)
    (lower : I₁ s.lower (h₁ ++ [.above (.unit request payload), .down (.unit device frame)]))
    (upper : I₂ s.upper (h₂ ++ [.down (.unit request payload)])) :
    ChainInv lo up I₁ I₂ s (H ++ [.down (.unit device frame)]) := by
  refine ⟨_, _, lower, upper, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp [deferrals.lower, deferrals.upper, deferrals.resolving, deferrals.failed,
    Item.asked, linked.up, linked.down, linked.failed, linked.waiting, below, cameEq, down, out, above, lost]

/-- The calls a join makes while an output waits on the layer below:
scheduling retries keeps the upper layer's invariant after it defers the
selected output. The resolution the output waits on is `JoinResolution`'s. -/
structure JoinCalls {L U Rq Rd N Rq' H : Type}
    (lower : layer.Layer L Rq Rd N) (upper : layer.Layer U Rq' Rq N)
    (inv : U → H → Prop) : Prop where
  want : ∀ {l l' now q w}, lower.want l now q = ok l' → lower.wake l' = ok w →
    ∃ r, lower.want_retry l now q = ok (r,l')
  defer : ∀ {u u' h now}, upper.deferred u now = ok u' → inv u' h →
    ∀ r, ∃ v, upper.deferred_for u now r = ok v ∧ inv v h
  progress : ∀ {u h}, inv u h → ∃ v, upper.lower_progress u = ok v ∧ inv v h

/-- An output deferred while the lower layer resolves: the join asks the
lower layer for a retry and for the resolution the output waits on
(`resolving_v6`, which answered `o` and left the lower layer in `l₂'`),
records it with the upper layer (`waiting_for_v6`, leaving it in `uw`), lets
the lower layer prepare its own output, and has the upper layer defer, with
the retry the lower layer asked. -/
theorem JoinCalls.later {L U Rq Rd N Rq' H : Type}
    {lower : layer.Layer L Rq Rd N} {upper : layer.Layer U Rq' Rq N}
    {inv : U → H → Prop} (laws : JoinCalls lower upper inv)
    {l l₁ prepared l₂ l₂' l₃ : L} {u u₁ uw u₂ : U} {h : H} {now w : U64}
    {pending p : layer.Pending Rq} {hd : layer.Header Rq}
    {next : Option (layer.Header Rd)} {retry : Option layer.Retry} {o : Option U64}
    (a : lower.prepare l now = ok (none,l₁))
    (b : upper.prepare u now = ok (some hd,u₁))
    (c : lower.header l₁ hd.requested = ok (.Later, prepared))
    (d : lower.want_retry prepared now hd.requested = ok (retry,l₂))
    (sw : (match o with
           | none => ok u₁
           | some t => upper.waiting_for_v6 u₁ t) = ok uw)
    (r : lower.resolving_v6 l₂ hd.requested = ok (o, l₂'))
    (e : layer.prepare_lower lower l₂' pending now = ok (next,l₃,p))
    (f : lower.wake l₃ = ok w)
    (g : upper.deferred uw now = ok u₂) (i : inv u₂ h) :
    ∃ v, layer.prepare_through lower upper l u pending now = ok (next,l₃,v,p) ∧ inv v h := by
  have k := laws.defer g i
  obtain ⟨v,dv,iv⟩ := k .OnLowerProgress
  obtain ⟨t,dt,it⟩ := k (.At w)
  cases o with
  | none =>
    cases Result.ok_injective sw
    cases retry with
    | none => exact ⟨u₂, by simp [layer.prepare_through,a,b,c,d,r,e,g], i⟩
    | some rr =>
      cases rr with
      | At x =>
        obtain ⟨v',dv',iv'⟩ := k (.At x)
        exact ⟨v', by simp [layer.prepare_through,a,b,c,d,r,e,dv'], iv'⟩
      | OnLowerProgress =>
        simp only [layer.prepare_through,a,b,c,d,r,e,bind_ok,uncurry_apply_pair]
        split
        · rw [f]
          simp only [bind_ok]
          split
          · split
            · exact ⟨t,by simp only [dt,bind_ok],it⟩
            · exact ⟨v,by simp only [dv,bind_ok],iv⟩
          · exact ⟨v,by simp only [dv,bind_ok],iv⟩
        · exact ⟨v,by simp only [dv,bind_ok],iv⟩
  | some hop =>
    simp only at sw
    cases retry with
    | none => exact ⟨u₂, by simp [layer.prepare_through,a,b,c,d,r,sw,e,g], i⟩
    | some rr =>
      cases rr with
      | At x =>
        obtain ⟨v',dv',iv'⟩ := k (.At x)
        exact ⟨v', by simp [layer.prepare_through,a,b,c,d,r,sw,e,dv'], iv'⟩
      | OnLowerProgress =>
        simp only [layer.prepare_through,a,b,c,d,r,sw,e,bind_ok,uncurry_apply_pair]
        split
        · rw [f]
          simp only [bind_ok]
          split
          · split
            · exact ⟨t,by simp only [dt,bind_ok],it⟩
            · exact ⟨v,by simp only [dv,bind_ok],iv⟩
          · exact ⟨v,by simp only [dv,bind_ok],iv⟩
        · exact ⟨v,by simp only [dv,bind_ok],iv⟩

/-- Layers that keep the defaults of `base/core/src/layer.rs` for these
calls (`want_retry` calls `want` and asks no retry, `deferred_for` calls
`deferred`, `lower_progress` does nothing) meet `JoinCalls`. -/
theorem JoinCalls.defaults {L U Rq Rd N Rq' H : Type}
    {lower : layer.Layer L Rq Rd N} {upper : layer.Layer U Rq' Rq N} {inv : U → H → Prop}
    (want : ∀ l now q, lower.want_retry l now q = layer.Layer.want_retry.default lower l now q)
    (defer : ∀ u now r, upper.deferred_for u now r = layer.Layer.deferred_for.default upper u now r)
    (progress : ∀ u, upper.lower_progress u = layer.Layer.lower_progress.default Rq' Rq N u) :
    JoinCalls lower upper inv where
  want := fun {l l' now q w} e _ => ⟨none, by simp [want, layer.Layer.want_retry.default, e]⟩
  defer := fun {u u' h now} e i r => ⟨u', by simp [defer, layer.Layer.deferred_for.default, e], i⟩
  progress := fun {u h} i => ⟨u, by simp [progress, layer.Layer.lower_progress.default], i⟩

#print axioms JoinCalls.later
#print axioms JoinCalls.defaults

/-- The lower layer's own output, as the chain's: `emit` writes it, `unsent`
drops it, and `deferred` marks it waiting, each as the lower layer's do. -/
theorem chain_lower_out
    (progress : ∀ {u h}, I₂ u h → ∃ v, up.LayerInst.lower_progress u = ok v ∧ I₂ v h)
    {s : layer.Chain L U Rq' Rq N}
    {H : List (Ev Bl Ab' Rq' Ur' Rd Rf Q' A' N)} {h₁ : List (Ev Bl Ab Rq Ur Rd Rf Q A N)}
    {h₂ : List (Ev Ab Ab' Rq' Ur' Rq Ur Q' A' N)} {t₁ : L} {u : U} {now : U64}
    {hd : layer.Header Rd} (i₂ : I₂ u h₂) (lk : Linked h₁ h₂)
    (eb : belows H = belows h₁) (ev : came H = came h₁) (ed : downs H = downs h₁)
    (eu : outs H = ups h₂) (ea : aboves H = aboves h₂)
    (eh : losts H = [] ∨
      ((∃ t now b t', lo.arrive t now b = ok (.Held, t')) ∧
       (∃ t now b y t', up.arrive t now b = ok (.Up y, t'))))
    (dk : KeepsDeferrals h₁ h₂ H)
    (ke : ∀ out : Slice U8, out.length = hd.len.val →
      ∃ s'' out', lo.LayerInst.emit t₁ now out = ok (s'', out') ∧ out'.length = hd.len.val ∧
        I₁ s'' (h₁ ++ [.down (.unit hd.requested out'.val)]))
    (ku : ∀ f : N, ∃ s'', lo.LayerInst.unsent t₁ now f = ok s'' ∧
      I₁ s'' (h₁ ++ [.down (.request hd.requested), .unsent f]))
    (kd : ∃ s'', lo.LayerInst.deferred t₁ now = ok s'' ∧
      I₁ s'' (h₁ ++ [.deferred (callTime now)])) :
    (∀ out : Slice U8, out.length = hd.len.val →
      ∃ s'' out', (chainT up lo tells learns).LayerInst.emit { s with lower := t₁, upper := u, pending := .Lower }
          now out = ok (s'', out') ∧ out'.length = hd.len.val ∧
        ChainInv lo up I₁ I₂ s'' (H ++ [.down (.unit hd.requested out'.val)])) ∧
    (∀ f : N, ∃ s'', (chainT up lo tells learns).LayerInst.unsent
        { s with lower := t₁, upper := u, pending := .Lower } now f = ok s'' ∧
      ChainInv lo up I₁ I₂ s'' (H ++ [.down (.request hd.requested), .unsent f])) ∧
    (∃ s'', (chainT up lo tells learns).LayerInst.deferred
        { s with lower := t₁, upper := u, pending := .Lower } now = ok s'' ∧
      ChainInv lo up I₁ I₂ s'' (H ++ [.deferred (callTime now)])) := by
  refine ⟨fun out hl' => ?_, fun f => ?_, ?_⟩
  · obtain ⟨t₁', out', ee, l', j₁'⟩ := ke out hl'
    obtain ⟨v,eprog,j₂⟩ := progress i₂
    refine ⟨{ s with lower := t₁', upper := v, pending := .Nothing }, out', ?_, l', _, h₂, j₁', j₂,
      ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [layer.Chain.Insts.Fictionet_coreLayerLayer.emit, layer.emit_through, ee, eprog]
    all_goals simp [dk.lower, dk.upper, dk.resolving, dk.failed, lk.up, lk.down, lk.failed, lk.waiting, eb, ev, ed, eu, ea, eh]
  · obtain ⟨t₁', eu', j₁'⟩ := ku f
    refine ⟨{ s with lower := t₁', upper := u, pending := .Nothing }, ?_, _, h₂, j₁', i₂,
      ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [layer.Chain.Insts.Fictionet_coreLayerLayer.unsent, layer.unsent_through, eu']
    all_goals simp [dk.lower, dk.upper, dk.resolving, dk.failed, lk.up, lk.down, lk.failed, lk.waiting, eb, ev, ed, eu, ea, eh]
  · obtain ⟨t₁', ed', j₁'⟩ := kd
    refine ⟨{ s with lower := t₁', upper := u, pending := .Nothing }, ?_, _, h₂, j₁', i₂,
      ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, deferreds_grow dk.lower (by simp), deferreds_grow_right dk.upper,
        by simp [dk.resolving], by simp [dk.failed]⟩
    · simp [layer.Chain.Insts.Fictionet_coreLayerLayer.deferred, layer.deferred_through, ed']
    all_goals simp [lk.up, lk.down, lk.failed, lk.waiting, eb, ev, ed, eu, ea, eh]

/-- The lower layer answered the resolution `o` an upper unit waits on and the
upper layer recorded its output waiting on it: each part's history grows by
its event, what crossed the chain does not, and the chain's links hold. -/
theorem chain_resolution_step {X : Prop} {H : List (Ev Bl Ab' Rq' Ur' Rd Rf Q' A' N)}
    {h₁ : List (Ev Bl Ab Rq Ur Rd Rf Q A N)} {h₂ : List (Ev Ab Ab' Rq' Ur' Rq Ur Q' A' N)}
    (o : Option U64) (lk : Linked h₁ h₂)
    (eb : belows H = belows h₁) (ev : came H = came h₁) (ed : downs H = downs h₁)
    (eu : outs H = ups h₂) (ea : aboves H = aboves h₂) (eh : losts H = [] ∨ X)
    (dk : KeepsDeferrals h₁ h₂ H) :
    Linked (h₁ ++ o.toList.map fun t => Ev.resolving t.val)
        (h₂ ++ o.toList.map fun t => Ev.waiting t.val) ∧
      belows H = belows (h₁ ++ o.toList.map fun t => Ev.resolving t.val) ∧
      came H = came (h₁ ++ o.toList.map fun t => Ev.resolving t.val) ∧
      downs H = downs (h₁ ++ o.toList.map fun t => Ev.resolving t.val) ∧
      outs H = ups (h₂ ++ o.toList.map fun t => Ev.waiting t.val) ∧
      aboves H = aboves (h₂ ++ o.toList.map fun t => Ev.waiting t.val) ∧
      (losts H = [] ∨ X) ∧
      KeepsDeferrals (h₁ ++ o.toList.map fun t => Ev.resolving t.val)
        (h₂ ++ o.toList.map fun t => Ev.waiting t.val) H := by
  cases o with
  | none =>
    simpa using (⟨lk, eb, ev, ed, eu, ea, eh, dk⟩ :
      Linked h₁ h₂ ∧ belows H = belows h₁ ∧ came H = came h₁ ∧ downs H = downs h₁ ∧
        outs H = ups h₂ ∧ aboves H = aboves h₂ ∧ (losts H = [] ∨ X) ∧ KeepsDeferrals h₁ h₂ H)
  | some t =>
    refine ⟨⟨?_, ?_, ?_, ?w⟩, ?_, ?_, ?_, ?_, ?_, eh, ⟨?_, ?_, ?r, ?_⟩⟩
    case w =>
      intro x hx
      simp at hx ⊢
      rcases hx with hx | rfl
      · simp [lk.waiting hx]
      · simp
    case r =>
      intro x hx
      have hx' := dk.resolving hx
      simp at hx'
      simp
      rcases hx' with hx' | hx' <;> simp [hx']
    all_goals simp [lk.up, lk.down, lk.failed, eb, ev, ed, eu, ea, dk.lower, dk.upper, dk.failed]

/-- A lower offer is returned before consulting the upper layer. Its
writeback and the later emit both retain the same joined histories. -/
theorem chain_prepare_lower_some {headerLo : Option (L → Prop)}
    (hl : Lawful lo api₁ b₁ back backM I₁ szM szD okT dL okL headerLo)
    (progress : ∀ {u h}, I₂ u h → ∃ v, up.LayerInst.lower_progress u = ok v ∧ I₂ v h)
    {s : layer.Chain L U Rq' Rq N} {lower : L}
    {H : List (Ev Bl Ab' Rq' Ur' Rd Rf Q' A' N)} {now : U64} {hd : layer.Header Rd}
    (ht : okT now) (inv : ChainInv lo up I₁ I₂ s H)
    (ran : lo.LayerInst.prepare s.lower now = ok (some hd, lower)) :
    let staged := { s with lower, pending := .Lower }
    ∃ h, ChainInv lo up I₁ I₂ staged h ∧
      ∀ out : Slice U8, out.length = hd.len.val →
        ∃ next bytes, (chainT up lo tells learns).LayerInst.emit staged now out = ok (next, bytes) ∧
          bytes.length = hd.len.val ∧ ChainInv lo up I₁ I₂ next (h ++ [.down (.unit hd.requested bytes.val)]) := by
  obtain ⟨h₁, h₂, i₁, i₂, lk, eb, ev, ed, eu, ea, eh, dk⟩ := inv
  obtain ⟨offer, staged, h₁', prepared, grown, next, ops⟩ := hl.prepare now ht i₁
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (prepared.symm.trans ran))
  obtain ⟨H₁, _, lk, eb, ev, ed, eu, ea, eh, dk⟩ :=
    chain_grown grown (GrownOnly.refl (P := False) (now := callTime now) h₂) lk eb ev ed eu ea eh dk
  obtain ⟨_, _, emit, unsent, deferred⟩ := ops hd rfl
  refine ⟨H₁, ⟨_, h₂, next, i₂, lk, eb, ev, ed, eu, ea, eh, dk⟩, ?_⟩
  exact (chain_lower_out (I₂ := I₂) (tells := tells) (learns := learns) (s := s) progress i₂ lk eb ev ed eu ea eh dk
    emit unsent deferred).1

theorem chain_prepare {headerUp : Option (U → Prop)} (retries : JoinCalls lo.LayerInst up.LayerInst I₂)
    (res : JoinResolution lo up I₁ I₂ okT)
    (hl : Lawful lo api₁ b₁ back backM I₁ szM szD okT dL okL)
    (hu : Lawful up api₂ b₂ backM backU I₂ szU szM okT dU okU headerUp)
    (hb : b₁ + b₂ ≤ Usize.max) {s : layer.Chain L U Rq' Rq N}
    {H : List (Ev Bl Ab' Rq' Ur' Rd Rf Q' A' N)} (now : U64) (ht : okT now)
    (inv : ChainInv lo up I₁ I₂ s H) :
    ∃ o s' H', (chainT up lo tells learns).LayerInst.prepare s now = ok (o, s') ∧
      GrownOnly (ChainInside lo up dL dU s now) (callTime now) H H' ∧
      ChainInv lo up I₁ I₂ s' H' ∧
      ∀ hd, o = some hd → hd.len.val ≤ b₁ + b₂ ∧ szD hd.requested hd.len.val ∧
        (∀ out : Slice U8, out.length = hd.len.val →
          ∃ s'' out', (chainT up lo tells learns).LayerInst.emit s' now out = ok (s'', out') ∧
            out'.length = hd.len.val ∧
            ChainInv lo up I₁ I₂ s'' (H' ++ [.down (.unit hd.requested out'.val)])) ∧
        (∀ f : N, ∃ s'', (chainT up lo tells learns).LayerInst.unsent s' now f = ok s'' ∧
          ChainInv lo up I₁ I₂ s'' (H' ++ [.down (.request hd.requested), .unsent f])) ∧
        (∃ s'', (chainT up lo tells learns).LayerInst.deferred s' now = ok s'' ∧
          ChainInv lo up I₁ I₂ s'' (H' ++ [.deferred (callTime now)])) := by
  obtain ⟨h₁, h₂, i₁, i₂, lk, eb, ev, ed, eu, ea, eh, dk⟩ := inv
  obtain ⟨o₁, s₁, h₁', ep₁, g₁, j₁, k₁⟩ := hl.prepare now ht i₁
  -- The chain logs the deferrals its lower part logged.
  obtain ⟨H₁, gH₁, lk, eb, ev, ed, eu, ea, eh, dk⟩ :=
    chain_grown g₁ (GrownOnly.refl (P := False) (now := callTime now) h₂) lk eb ev ed eu ea eh dk
  have gH₁ := gH₁.mono (P' := ChainInside lo up dL dU s now) fun p => Or.inl (p.resolve_right id)
  cases o₁ with
  | some hd₁ =>
    obtain ⟨bd, sd, ke, ku, kd⟩ := k₁ hd₁ rfl
    refine ⟨some hd₁, { s with lower := s₁, upper := s.upper, pending := .Lower }, H₁, ?_, gH₁,
      ⟨_, h₂, j₁, i₂, lk, eb, ev, ed, eu, ea, eh, dk⟩, ?_⟩
    · simp [layer.Chain.Insts.Fictionet_coreLayerLayer.prepare, layer.prepare_through, ep₁]
    · rintro hd ⟨⟩
      exact ⟨by omega, sd, chain_lower_out (I₂ := I₂) (s := s) retries.progress i₂ lk eb ev ed eu ea eh dk ke ku kd⟩
  | none =>
    obtain ⟨o₂, s₂, h₂', ep₂, g₂, j₂, k₂⟩ := hu.prepare now ht i₂
    -- The chain logs the deferrals its upper part logged.
    obtain ⟨H₂, gH₂, lk, eb, ev, ed, eu, ea, eh, dk⟩ :=
      chain_grown (GrownOnly.refl (P := False) (now := callTime now) h₁') g₂ lk eb ev ed eu ea eh dk
    have gH := gH₁.trans (gH₂.mono fun p => Or.inr ⟨s₁, ep₁, Or.inl (p.resolve_left id)⟩)
    cases o₂ with
    | none =>
      refine ⟨none, { s with lower := s₁, upper := s₂, pending := .Nothing }, H₂, ?_, gH,
        ⟨_, _, j₁, j₂, lk, eb, ev, ed, eu, ea, eh, dk⟩, fun hd h => by cases h⟩
      simp [layer.Chain.Insts.Fictionet_coreLayerLayer.prepare, layer.prepare_through, ep₁, ep₂]
    | some unit =>
      obtain ⟨bu, sdu, k₂, ku₂, kd₂⟩ := k₂ unit rfl
      obtain ⟨o₃, prepared₁, ehd, ih₁, _, kh, kn⟩ := hl.header unit.requested j₁
      -- After the lower layer was told (`want`) or the upper layer's unit dropped
      -- (`unsent`): the lower layer's own output, if it has one.
      have after : ∀ (t₃ : L) (u : U) (H₀ : List (Ev Bl Ab' Rq' Ur' Rd Rf Q' A' N)),
          ChainInv lo up I₁ I₂ { s with lower := t₃, upper := u } H₀ →
          ∃ o s' H', layer.prepare_lower lo.LayerInst t₃ s.pending now = ok (o, s'.lower, s'.pending) ∧
            s'.upper = u ∧ GrownOnly (dL t₃ now ∨ False) (callTime now) H₀ H' ∧ ChainInv lo up I₁ I₂ s' H' ∧
            ∀ hd, o = some hd → hd.len.val ≤ b₁ + b₂ ∧ szD hd.requested hd.len.val ∧
              (∀ out : Slice U8, out.length = hd.len.val →
                ∃ s'' out', (chainT up lo tells learns).LayerInst.emit s' now out = ok (s'', out') ∧
                  out'.length = hd.len.val ∧
                  ChainInv lo up I₁ I₂ s'' (H' ++ [.down (.unit hd.requested out'.val)])) ∧
              (∀ f : N, ∃ s'', (chainT up lo tells learns).LayerInst.unsent s' now f = ok s'' ∧
                ChainInv lo up I₁ I₂ s'' (H' ++ [.down (.request hd.requested), .unsent f])) ∧
              (∃ s'', (chainT up lo tells learns).LayerInst.deferred s' now = ok s'' ∧
                ChainInv lo up I₁ I₂ s'' (H' ++ [.deferred (callTime now)])) := by
        intro t₃ u H₀ ⟨h₃, h₄, j₃, i₄, lk', eb', ev', ed', eu', ea', eh', dk'⟩
        obtain ⟨o₄, s₄, h₃', ep₄, g₄, j₄, k₄⟩ := hl.prepare now ht j₃
        obtain ⟨H', gH', lk', eb', ev', ed', eu', ea', eh', dk'⟩ :=
          chain_grown g₄ (GrownOnly.refl (P := False) (now := callTime now) h₄) lk' eb' ev' ed' eu' ea' eh' dk'
        cases o₄ with
        | none =>
          exact ⟨none, { s with lower := s₄, upper := u, pending := .Nothing }, H', by
            simp [layer.prepare_lower, ep₄], rfl, gH', ⟨_, h₄, j₄, i₄, lk', eb', ev', ed', eu', ea',
            eh', dk'⟩, fun hd h => by cases h⟩
        | some hd₄ =>
          obtain ⟨bd, sd, ke, ku, kd⟩ := k₄ hd₄ rfl
          refine ⟨some hd₄, { s with lower := s₄, upper := u, pending := .Lower }, H', by
            simp [layer.prepare_lower, ep₄], rfl, gH', ⟨_, h₄, j₄, i₄, lk', eb', ev', ed', eu', ea',
            eh', dk'⟩, ?_⟩
          rintro hd ⟨⟩
          exact ⟨by omega, sd, chain_lower_out (I₂ := I₂) (s := s) retries.progress i₄ lk' eb' ev' ed' eu' ea' eh' dk' ke ku kd⟩
      cases o₃ with
      | Later =>
        obtain ⟨s₃, ew, j₃⟩ := hl.want now ht unit.requested ih₁
        obtain ⟨w, wake⟩ := hl.wake j₃
        obtain ⟨retry, er⟩ := retries.want ew wake
        -- The lower layer answers the resolution the unit waits on; the upper
        -- layer records its output waiting on it, then defers it.
        obtain ⟨ro, s₃', eres, j₃'⟩ := res.resolving unit.requested j₃
        obtain ⟨u₂, ed₂, j₂d⟩ := kd₂
        obtain ⟨uw, u₂', sw, ed₂', j₂d'⟩ : ∃ uw u₂',
            (match (generalizing := false) ro with
             | none => ok s₂
             | some t => up.LayerInst.waiting_for_v6 s₂ t) = ok uw ∧
            up.LayerInst.deferred uw now = ok u₂' ∧
            I₂ u₂' ((h₂' ++ ro.toList.map fun t => Ev.waiting t.val) ++ [Ev.deferred (callTime now)]) := by
          cases ro with
          | none => exact ⟨s₂, u₂, rfl, ed₂, by simpa using j₂d⟩
          | some t =>
            obtain ⟨w', d, ew', ed', i'⟩ := res.waiting (hd := unit) t j₃ eres ed₂ j₂d i₂ ep₂ j₂
            exact ⟨w', d, ew', ed', by simpa using i'⟩
        obtain ⟨lk, eb, ev, ed, eu, ea, eh, dk⟩ := chain_resolution_step ro lk eb ev ed eu ea eh dk
        have ready : ∃ o t p w, layer.prepare_lower lo.LayerInst s₃' s.pending now =
            ok (o,t,p) ∧ lo.LayerInst.wake t = ok w := by
          obtain ⟨o,t,_,prep,_,inv,_⟩ := hl.prepare now ht j₃'
          obtain ⟨w,e⟩ := hl.wake inv
          cases o with
          | none => exact ⟨none,t,.Nothing,w,by simp [layer.prepare_lower,prep],e⟩
          | some x => exact ⟨some x,t,.Lower,w,by simp [layer.prepare_lower,prep],e⟩
        obtain ⟨next,t,p,w,prep,ewake⟩ := ready
        obtain ⟨s₂d,run,j₂d⟩ := retries.later ep₁ ep₂ ehd er sw eres prep ewake ed₂' j₂d'
        -- The upper part's output deferred inside the chain: the chain logs it too.
        obtain ⟨H₃, gH₃, lk, eb, ev, ed, eu, ea, eh, dk⟩ :=
          chain_grown (GrownOnly.refl (P := False) (now := callTime now) _)
            (GrownOnly.one (P := True) trivial _) lk eb ev ed eu ea eh dk
        obtain ⟨o, s', H', ep, eup, gH', inv', k⟩ :=
          after s₃' s₂d H₃ ⟨_, _, j₃', j₂d, lk, eb, ev, ed, eu, ea, eh, dk⟩
        have later : ChainInside lo up dL dU s now :=
          Or.inr ⟨s₁, ep₁, Or.inr ⟨unit, s₂, ep₂, Or.inl ⟨prepared₁, ehd⟩⟩⟩
        refine ⟨o, s', H', ?_, gH.trans ((gH₃.mono fun _ => later).trans (gH'.mono fun _ => later)),
          inv', k⟩
        rcases s' with ⟨l', u', p'⟩
        simp only at eup ep
        subst eup
        rw [prep] at ep
        cases Result.ok_injective ep
        simp [layer.Chain.Insts.Fictionet_coreLayerLayer.prepare,run]
      | Never f =>
        obtain ⟨s₂', eus, j₂'⟩ := ku₂ f
        obtain ⟨o, s', H', ep, eup, gH', inv', k⟩ := after prepared₁ s₂' H₂ ⟨_, _, kn f rfl now ht, j₂',
          ⟨by simp [lk.up], by simp [Item.asked, lk.down], by simp [lk.failed], by simp [lk.waiting]⟩, by simp [eb], by simp [ev],
          by simp [ed], by simp [eu], by simp [ea], eh, by simp [dk.lower], by simp [dk.upper],
          by simp [dk.resolving], by simp [dk.failed]⟩
        refine ⟨o, s', H', ?_, gH.trans (gH'.mono fun p =>
          Or.inr ⟨s₁, ep₁, Or.inr ⟨unit, s₂, ep₂, Or.inr ⟨f, prepared₁, ehd, p.resolve_right id⟩⟩⟩), inv', k⟩
        rcases s' with ⟨l', u', p'⟩
        simp only at eup ep
        subst eup
        simp [layer.Chain.Insts.Fictionet_coreLayerLayer.prepare, layer.prepare_through, ep₁, ep₂,
          ehd, eus, ep]
      | Now outer =>
        obtain ⟨bo, bol, kw, uw⟩ := kh outer rfl
        obtain ⟨en, een, hen⟩ := usize_add (x := outer.len) (y := unit.len) (by omega)
        have hsd : szD outer.requested (max en.val outer.least.val) := by
          let dummy : Slice U8 := Slice.from (List.replicate en.val 0#u8) (by simp; scalar_tac)
          have hdl : outer.len.val ≤ dummy.length := by simp [dummy, Slice.length]; omega
          have hdsz : szM unit.requested (dummy.length - outer.len.val) := by
            have : dummy.length - outer.len.val = unit.len.val := by simp [dummy, Slice.length]; omega
            rw [this]; exact sdu
          obtain ⟨_, out', _, hl', _, sd', _⟩ := kw now ht dummy hdl hdsz
          have hpl : (pad outer.least.val out'.val).length = max en.val outer.least.val := by
            rw [pad_length]
            have : out'.val.length = en.val := by simpa [dummy, Slice.length] using hl'
            omega
          rwa [hpl] at sd'
        -- The chain's output, of the length its `prepare` answers either way.
        have emitOk : ∀ L' : Usize, L'.val = max en.val outer.least.val →
            ∀ out : Slice U8, out.length = L'.val →
            ∃ s'' out', (chainT up lo tells learns).LayerInst.emit
                { s with lower := prepared₁, upper := s₂, pending := .Upper outer.len unit.requested en }
                now out = ok (s'', out') ∧ out'.length = L'.val ∧
              ChainInv lo up I₁ I₂ s'' (H₂ ++ [.down (.unit outer.requested out'.val)]) := by
          intro L' hL out hout
          simp only [Slice.length] at hout
          have hend : en.val ≤ out.val.length := by omega
          obtain ⟨sub, back1, ei1, hsub, hb1⟩ := index_range_mut out outer.len en
            ⟨by omega, by simp only [Slice.length]; omega⟩
          have hsubl : sub.length = unit.len.val := by
            simp only [Slice.length, hsub, List.slice_length]; omega
          obtain ⟨s₂', s1, ee₂, l2, j₂'⟩ := k₂ sub hsubl
          have hs1 : s1.val.length = unit.len.val := by simpa [Slice.length] using l2
          have hout1 : (back1 s1).val = out.val.take outer.len.val ++ s1.val ++
              out.val.drop en.val := by
            rw [hb1, setSlice_eq (by omega), hs1, hen]
          have hl1 : (back1 s1).val.length = out.val.length := by
            rw [hb1, List.length_setSlice!]
          obtain ⟨sub2, back2, ei2, hsub2, hb2⟩ := index_to_mut (back1 s1) en
            (by simp only [Slice.length]; omega)
          have htake : (out.val.take outer.len.val).length = outer.len.val := by
            simp; omega
          have hsub2v : sub2.val = out.val.take outer.len.val ++ s1.val := by
            rw [hsub2, hout1, List.slice_zero_j, List.take_left' (by simp [htake, hs1, hen])]
          have hsub2l : outer.len.val ≤ sub2.length := by
            simp only [Slice.length, hsub2v, List.length_append, htake]; omega
          have hsub2sz : szM unit.requested (sub2.length - outer.len.val) := by
            have : sub2.length - outer.len.val = unit.len.val := by
              simp only [Slice.length, hsub2v, List.length_append, htake, hs1]; omega
            rw [this]; exact sdu
          obtain ⟨s₁', s3, ew₁, l3, d3, -, j₁'⟩ := kw now ht sub2 hsub2l hsub2sz
          have hs3 : s3.val.length = en.val := by
            have := l3; simp only [Slice.length, hsub2v, List.length_append, htake, hs1] at this
            omega
          have hdrop : sub2.val.drop outer.len.val = s1.val := by
            rw [hsub2v, List.drop_left' htake]
          have hout2 : (back2 s3).val = s3.val ++ (back1 s1).val.drop en.val := by
            rw [hb2, setSlice_eq (by omega)]
            simp [hs3]
          have hl2 : (back2 s3).val.length = out.val.length := by
            rw [hb2, List.length_setSlice!, hl1]
          by_cases cf : en.val < out.val.length
          · obtain ⟨back3, ei3, hb3⟩ := index_from (back2 s3) en
              (by simp only [Slice.length]; omega)
            obtain ⟨z, ez, hz⟩ := fill_zero ((back2 s3).drop en)
            have hL : out.val.length = outer.least.val := by omega
            have hzl : z.val = List.replicate (outer.least.val - en.val) 0#u8 := by
              rw [hz]; congr 1
              simp only [Slice.length, Slice.getElem!_val_drop, List.length_drop, hl2]; omega
            have hfin : (back3 z).val = pad outer.least.val s3.val := by
              rw [hb3, setSlice_eq (by rw [hzl]; simp; omega), hzl, hout2, List.take_left' hs3,
                List.drop_of_length_le (by simp [List.length_drop, hl1, hs3]; omega)]
              simp [pad, hs3]
            refine ⟨{ s with lower := s₁', upper := s₂', pending := .Nothing }, back3 z, ?_, ?_, ?_⟩
            · simp [layer.Chain.Insts.Fictionet_coreLayerLayer.emit, layer.emit_through, ei1, ee₂,
                ei2, ew₁, Slice.len_val, Slice.length, hl2, cf, ei3, ez]
            · simp only [Slice.length]; rw [hfin]; simp [pad, hs3]; omega
            · exact chain_record_forwarded_unit unit.requested s1.val outer.requested (back3 z).val
                lk eb ev ed eu ea eh dk (by simpa only [hdrop, hfin] using j₁') j₂'
          · have hL : out.val.length = en.val := by omega
            have hfin : (back2 s3).val = pad outer.least.val s3.val := by
              rw [pad_of_le (by omega), hout2, List.drop_of_length_le (by omega)]
              simp
            refine ⟨{ s with lower := s₁', upper := s₂', pending := .Nothing }, back2 s3, ?_, ?_, ?_⟩
            · simp [layer.Chain.Insts.Fictionet_coreLayerLayer.emit, layer.emit_through, ei1, ee₂,
                ei2, ew₁, Slice.len_val, Slice.length, hl2, hL]
            · simp only [Slice.length]; omega
            · exact chain_record_forwarded_unit unit.requested s1.val outer.requested (back2 s3).val
                lk eb ev ed eu ea eh dk (by simpa only [hdrop, hfin] using j₁') j₂'
        -- The chain's output dropped: the upper layer drops its unit, the lower
        -- layer passes the error up as its SEND's.
        have unsentOk : ∀ f : N, ∃ s'', (chainT up lo tells learns).LayerInst.unsent
              { s with lower := prepared₁, upper := s₂, pending := .Upper outer.len unit.requested en }
              now f = ok s'' ∧
            ChainInv lo up I₁ I₂ s'' (H₂ ++ [.down (.request outer.requested), .unsent f]) := by
          intro f
          -- The lower layer translates the refusal for the upper layer.
          obtain ⟨g, eg, ju⟩ := uw f false
          change lo.LayerInst.forward_refusal prepared₁ f = ok g at eg
          obtain ⟨s₂', eus, j₂'⟩ := ku₂ g
          refine ⟨{ s with lower := prepared₁, upper := s₂', pending := .Nothing }, ?_, _, _, ju now ht, j₂',
            ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · simp [layer.Chain.Insts.Fictionet_coreLayerLayer.unsent, layer.unsent_through, eg, eus]
          all_goals simp [dk.lower, dk.upper, dk.resolving, dk.failed, Item.asked, lk.up, lk.down, lk.failed, lk.waiting, eb, ev, ed, eu, ea, eh]
        have deferredOk : ∃ s'', (chainT up lo tells learns).LayerInst.deferred
              { s with lower := prepared₁, upper := s₂, pending := .Upper outer.len unit.requested en }
              now = ok s'' ∧
            ChainInv lo up I₁ I₂ s'' (H₂ ++ [.deferred (callTime now)]) := by
          obtain ⟨s₂d, ed₂, j₂d⟩ := kd₂
          refine ⟨{ s with lower := prepared₁, upper := s₂d, pending := .Nothing }, ?_, _, _, ih₁, j₂d,
            ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, deferreds_grow_right dk.lower, deferreds_grow dk.upper (by simp),
              by simp [dk.resolving], by simp [dk.failed]⟩
          · simp [layer.Chain.Insts.Fictionet_coreLayerLayer.deferred, layer.deferred_through, ed₂]
          all_goals simp [lk.up, lk.down, lk.failed, lk.waiting, eb, ev, ed, eu, ea, eh]
        by_cases c : en.val < outer.least.val
        · refine ⟨some { outer with len := outer.least, least := 0#usize },
            { s with lower := prepared₁, upper := s₂, pending := .Upper outer.len unit.requested en }, H₂, ?_,
            gH, ⟨_, _, ih₁, j₂, lk, eb, ev, ed, eu, ea, eh, dk⟩, ?_⟩
          · simp [layer.Chain.Insts.Fictionet_coreLayerLayer.prepare, layer.prepare_through, ep₁,
              ep₂, ehd, een, c]
          rintro hd ⟨⟩
          have hmax : outer.least.val = max en.val outer.least.val := by omega
          exact ⟨by simp only; omega, by change szD outer.requested outer.least.val; rw [hmax]; exact hsd,
            emitOk _ (by simp only; omega), unsentOk, deferredOk⟩
        · refine ⟨some { outer with len := en, least := 0#usize },
            { s with lower := prepared₁, upper := s₂, pending := .Upper outer.len unit.requested en }, H₂, ?_,
            gH, ⟨_, _, ih₁, j₂, lk, eb, ev, ed, eu, ea, eh, dk⟩, ?_⟩
          · simp [layer.Chain.Insts.Fictionet_coreLayerLayer.prepare, layer.prepare_through, ep₁,
              ep₂, ehd, een, c]
          rintro hd ⟨⟩
          have hmax : en.val = max en.val outer.least.val := by omega
          exact ⟨by simp only; omega, by change szD outer.requested en.val; rw [hmax]; exact hsd,
            emitOk _ (by simp only; omega), unsentOk, deferredOk⟩

/-- A chain is lawful, its parts linked, when its lower layer is lawful and
takes refusals of what it hands up, its upper layer is lawful and refuses
only with refusals that hold the record it was given, as the lower layer
reads them, and their lengths add up inside a `usize`. -/
theorem chain_lawful (lessons : HeldLessons lo up tells learns I₁ I₂ backM backU okT valid)
    (retries : JoinCalls lo.LayerInst up.LayerInst I₂) (res : JoinResolution lo up I₁ I₂ okT)
    (hl : Lawful lo api₁ b₁ back backM I₁ szM szD okT dL okL) (ha : Answers lo backM I₁ okT okL)
    (hu : Lawful up api₂ b₂ backM backU I₂ szU szM okT dU okU) (hpu : PadsNothing up (fun t => ∃ h, I₂ t h))
    (hb : b₁ + b₂ ≤ Usize.max) (hand : HandsOff I₁ okU) :
    Lawful (chainT up lo tells learns) (chainApi (L := L) api₂) (b₁ + b₂)
      back backU (ChainInv lo up I₁ I₂) szU szD okT (ChainInside lo up dL dU) okL where
  arrive now ht b okb inv := chain_arrive lessons hl ha hu hand now ht b okb inv
  pull now ht inv := chain_pull lessons.toLessons res hl ha hu hand now ht inv
  call now ht q ha inv := chain_call hu now ht q ha inv
  header rq inv := chain_header hl hu hpu hb rq inv
  want now ht rq inv := chain_want hl hu now ht rq inv
  prepare now ht inv := chain_prepare retries res hl hu hb now ht inv
  unblocked := by
    intro s H ⟨h₁, h₂, i₁, i₂, lk, eb, ev, ed, eu, ea, eh, dk⟩
    obtain ⟨u', eu', i₂'⟩ := hu.unblocked i₂
    exact ⟨{ s with upper := u' },
      by simp [chainT, layer.Chain.Insts.Fictionet_coreLayerLayer.unblocked, eu'],
      h₁, h₂, i₁, i₂', lk, eb, ev, ed, eu, ea, eh, dk⟩
  wake inv := chain_wake hl hu inv


structure JoinLessons (lo : layer.Takes L Bl Ab Rf Ur Rq Rd N KL)
    (up : layer.Takes U Ab Ab' Ur Ur' Rq' Rq N KU)
    (tells : layer.Told L Lesson) (learns : layer.Learns U Lesson)
    (I₁ : L → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop)
    (I₂ : U → List (Ev Ab Ab' Rq' Ur' Rq Ur Q' A' N) → Prop)
    (backM : Ur → Ab → Prop) (backU : Ur' → Ab' → Prop)
    (okT : U64 → Prop) (valid : Lesson → Prop) : Prop
    extends HeldLessons lo up tells learns I₁ I₂ backM backU okT valid where
  compat : ∀ {u u' v o h now why}, okT now → learns.learned u = ok (o,u') →
    up.refused u now why = ok v → I₂ v h → ∃ v', up.refused u' now why = ok v' ∧ I₂ v' h

/-- The retry operations associated with this particular pair of layers. -/
abbrev JoinLessons.Operations (_ : JoinLessons lo up tells learns I₁ I₂ backM backU okT valid) :=
  JoinCalls lo.LayerInst up.LayerInst I₂

/-- A join where the upper layer learns nothing: its `learned` always answers
`none` and leaves it as it was, so no lesson reaches the lower layer. -/
theorem JoinLessons.of_stutter
    {tell : layer.Told L layer.NoLesson} {read : layer.Learns U layer.NoLesson}
    (stutter : ∀ s, read.learned s = ok (none, s)) :
    JoinLessons lo up tell read I₁ I₂ backM backU okT (fun _ => False) where
  learned := fun {s h} kept => ⟨none, s, stutter s, kept, by simp⟩
  told := fun _ _ impossible => False.elim impossible
  release := fun _ _ _ _ impossible => False.elim impossible
  held := fun {s h now} _ held => ⟨none, s, stutter s, held, by simp⟩
  compat := by
    intro s s' v o h now why _ learned answer kept
    rw [stutter] at learned
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective learned)
    exact ⟨v, answer, kept⟩

/-- A chain takes a refusal of what it handed up when its upper layer does:
`Chain::refused` gives it to the upper layer, which handed the record up.
So a chain is a lower layer like any other, and chains nest on either
side. -/
theorem chain_answers {headerLo : Option (L → Prop)} {headerUp : Option (U → Prop)} (lessons : JoinLessons lo up tells learns I₁ I₂ backM backU okT valid)
    (res : JoinResolution lo up I₁ I₂ okT)
    (hl : Lawful lo api₁ b₁ back backM I₁ szM szD okT dL okL headerLo)
    (ha : Answers lo backM I₁ okT okL) (hu : Lawful up api₂ b₂ backM backU I₂ szU szM okT dU okU headerUp)
    (hau : Answers up backU I₂ okT okU) (hand : HandsOff I₁ okU) :
    Answers (chainT up lo tells learns) backU (ChainInv lo up I₁ I₂) okT okL where
  refused := by
    intro s H s' now ht b y why okb inv ea hb
    obtain ⟨h₁, h₂, i₁, i₂, lk, eb, ev, ed, eu, ea', eh, dk⟩ := inv
    obtain ⟨a₁, s₁, e₁, hb₁, j₁⟩ := hl.arrive now ht b okb i₁
    rcases j₁ with ⟨ls₁, j₁, hk₁⟩ | ⟨rfl, j₁⟩
    · cases a₁ with
      | Done =>
        obtain ⟨u', eu', -⟩ := hu.unblocked i₂
        simp [layer.Chain.Insts.Fictionet_coreLayerTakes.arrive, layer.arrive_through, e₁, eu'] at ea
      | Refused f =>
        simp [layer.Chain.Insts.Fictionet_coreLayerTakes.arrive, layer.arrive_through, e₁] at ea
      | Held =>
        obtain ⟨l', u', eht, -⟩ := chain_held lessons.toHeldLessons hu hand now ht b i₂ lk eb ev ed eu ea' eh dk ls₁
          ⟨_, _, _, _, e₁⟩ (hk₁ rfl)
        simp [layer.Chain.Insts.Fictionet_coreLayerTakes.arrive, layer.arrive_through, e₁,
          eht] at ea
      | Up x =>
        have j₁ := j₁ (by intro c; cases c)
        have okx := hand _ _ x j₁ (by simp [answer])
        obtain ⟨a₂, s₂, e₂, hb₂, j₂⟩ := hu.arrive now ht x okx i₂
        rcases j₂ with ⟨ls₂, j₂, hk₂⟩ | ⟨rfl, j₂⟩
        · cases a₂ with
          | Done =>
            obtain ⟨_,_,et,-⟩ := lessons.toLessons.teach ht j₁ (j₂ (by intro c; cases c))
            simp [layer.Chain.Insts.Fictionet_coreLayerTakes.arrive, layer.arrive_through, layer.up_through, et, e₁,
              e₂] at ea
          | Held =>
            obtain ⟨_,_,et,-⟩ := lessons.toHeldLessons.teach_held ht j₁ (hk₂ rfl)
            simp [layer.Chain.Insts.Fictionet_coreLayerTakes.arrive, layer.arrive_through, layer.up_through, et, e₁,
              e₂] at ea
          | Refused w =>
            obtain ⟨s₃, e₃, j₃⟩ := ha.refused now ht b x w okb i₁ e₁ hb₂
            obtain ⟨_,_,et,-⟩ := lessons.toLessons.teach ht j₃ (j₂ (by intro c; cases c))
            simp [layer.Chain.Insts.Fictionet_coreLayerTakes.arrive, layer.arrive_through, layer.up_through, et, e₁,
              e₂, e₃] at ea
          | Up y' =>
            obtain ⟨l',_,et,il,_,o,elearn⟩ := lessons.toLessons.teach_read ht j₁ (j₂ (by intro c; cases c))
            simp [layer.Chain.Insts.Fictionet_coreLayerTakes.arrive, layer.arrive_through, layer.up_through, et, e₁,
              e₂] at ea
            obtain ⟨rfl, rfl⟩ := ea
            obtain ⟨s₃, er, j₃⟩ := hau.refused now ht x y' why okx i₂ e₂ hb
            obtain ⟨s₄,er',j₄⟩ := lessons.compat ht elearn er j₃
            refine ⟨{ s with lower := l', upper := s₄ }, ?_, _, _, il, j₄,
              ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · simp [layer.Chain.Insts.Fictionet_coreLayerTakes.refused, er']
            all_goals simp [dk.lower, dk.upper, dk.resolving, dk.failed, answer, lk.up, lk.down, lk.failed, lk.waiting, eb, ev, ed, eu, ea', eh]
        · obtain ⟨_,_,et,-⟩ := lessons.toLessons.teach ht j₁ j₂
          simp [layer.Chain.Insts.Fictionet_coreLayerTakes.arrive, layer.arrive_through, layer.up_through, et, e₁,
            e₂] at ea
    · obtain ⟨u', eu', -⟩ := hu.unblocked i₂
      simp [layer.Chain.Insts.Fictionet_coreLayerTakes.arrive, layer.arrive_through, e₁, eu'] at ea
  pulled := by
    intro s H s' now ht y why inv ep hb
    obtain ⟨h₁, h₂, i₁, i₂, lk, eb, ev, ed, eu, ea', eh, dk⟩ := inv
    obtain ⟨p₁, s₁, e₁, j₁⟩ := hl.pull now ht i₁
    cases p₁ with
    | Nothing =>
      obtain ⟨p₂, s₂, e₂, j₂⟩ := hu.pull now ht i₂
      cases p₂ with
      | Up y' =>
        simp [layer.Chain.Insts.Fictionet_coreLayerTakes.pull, layer.pull_through, e₁, e₂] at ep
        obtain ⟨rfl, rfl⟩ := ep
        obtain ⟨s₃, er, j₃⟩ := hau.pulled now ht y' why i₂ e₂ hb
        refine ⟨{ s with lower := s₁, upper := s₃ }, by simp [layer.Chain.Insts.Fictionet_coreLayerTakes.refused, er], _, _,
          (by simpa [pulled] using j₁), j₃, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        all_goals simp [dk.lower, dk.upper, dk.resolving, dk.failed, pulled, lk.up, lk.down, lk.failed, lk.waiting, eb, ev, ed, eu, ea', eh]
      | Taken => simp [layer.Chain.Insts.Fictionet_coreLayerTakes.pull, layer.pull_through, e₁, e₂] at ep
      | Nothing => simp [layer.Chain.Insts.Fictionet_coreLayerTakes.pull, layer.pull_through, e₁, e₂] at ep
    | Taken =>
      -- A pull whose lower part took a step answers `Taken` whatever comes
      -- after (a resolution failure it owes goes to the upper part first),
      -- so it never hands up the record refused here.
      obtain ⟨notice, l', read, -⟩ := res.takeFailed j₁
      cases notice with
      | none =>
        obtain ⟨_, eu', -⟩ := hu.unblocked i₂
        simp [layer.Chain.Insts.Fictionet_coreLayerTakes.pull, layer.pull_through, e₁, read, eu'] at ep
      | some t =>
        obtain ⟨u₁, report, iu⟩ := res.failed t j₁ read ht i₂
        obtain ⟨_, eu', -⟩ := hu.unblocked iu
        simp [layer.Chain.Insts.Fictionet_coreLayerTakes.pull, layer.pull_through, e₁, read, report,
          eu'] at ep
    | Up x =>
      have okx := hand _ _ x j₁ (by simp [pulled])
      obtain ⟨a₂, s₂, e₂, hb₂, j₂⟩ := hu.arrive now ht x okx i₂
      rcases j₂ with ⟨ls₂, j₂, hk₂⟩ | ⟨rfl, j₂⟩
      · cases a₂ with
        | Done =>
          obtain ⟨_,_,et,-⟩ := lessons.toLessons.teach ht j₁ (j₂ (by intro c; cases c))
          simp [layer.Chain.Insts.Fictionet_coreLayerTakes.pull, layer.pull_through, layer.pulled_up, et, e₁, e₂] at ep
        | Held =>
          obtain ⟨s₂', er₂, j₂'⟩ := (hk₂ rfl).drop
          obtain ⟨_,_,et,-⟩ := lessons.toLessons.teach ht j₁ j₂'
          simp [layer.Chain.Insts.Fictionet_coreLayerTakes.pull, layer.pull_through, layer.pulled_up, et, e₁, e₂, er₂] at ep
        | Refused w =>
          obtain ⟨s₃, e₃, j₃⟩ := ha.pulled now ht x w i₁ e₁ hb₂
          obtain ⟨_,_,et,-⟩ := lessons.toLessons.teach ht j₃ (j₂ (by intro c; cases c))
          simp [layer.Chain.Insts.Fictionet_coreLayerTakes.pull, layer.pull_through, layer.pulled_up, et, e₁, e₂, e₃] at ep
        | Up y' =>
          obtain ⟨l',_,et,il,_,o,elearn⟩ := lessons.toLessons.teach_read ht j₁ (j₂ (by intro c; cases c))
          simp [layer.Chain.Insts.Fictionet_coreLayerTakes.pull, layer.pull_through, layer.pulled_up, et, e₁, e₂] at ep
          obtain ⟨rfl, rfl⟩ := ep
          obtain ⟨s₃, er, j₃⟩ := hau.refused now ht x y' why okx i₂ e₂ hb
          obtain ⟨s₄,er',j₄⟩ := lessons.compat ht elearn er j₃
          refine ⟨{ s with lower := l', upper := s₄ }, by simp [layer.Chain.Insts.Fictionet_coreLayerTakes.refused, er'], _, _, il, j₄,
            ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          all_goals simp [dk.lower, dk.upper, dk.resolving, dk.failed, pulled, answer, lk.up, lk.down, lk.failed, lk.waiting, eb, ev, ed, eu, ea', eh]
      · obtain ⟨_,_,et,-⟩ := lessons.toLessons.teach ht j₁ j₂
        simp [layer.Chain.Insts.Fictionet_coreLayerTakes.pull, layer.pull_through, layer.pulled_up, et, e₁, e₂] at ep

/-- A chain pads nothing behind its header when neither of its layers
does: its least length is its lower layer's, or its upper layer's behind
the lower header, and neither passes the header. -/
theorem chain_padsNothing (hl : Lawful lo api₁ b₁ back backM I₁ szM szD okT dL okL)
    (hu : Lawful up api₂ b₂ backM backU I₂ szU szM okT dU okU)
    (hb : b₁ + b₂ ≤ Usize.max) (hpl : PadsNothing lo (fun t => ∃ h, I₁ t h))
    (hpu : PadsNothing up (fun t => ∃ h, I₂ t h)) :
    PadsNothing (chainT up lo tells learns) (fun t => ∃ H, ChainInv lo up I₁ I₂ t H) := by
  rintro s prepared rq hd ⟨H, h₁, h₂, i₁, i₂, -⟩ e
  obtain ⟨o₂, prepared₂, eh₂, _, _, k₂, -⟩ := hu.header rq i₂
  cases o₂ with
  | Later =>
    simp [layer.Chain.Insts.Fictionet_coreLayerLayer.header, layer.header_through, eh₂] at e
  | Never f =>
    simp [layer.Chain.Insts.Fictionet_coreLayerLayer.header, layer.header_through, eh₂] at e
  | Now inner =>
    have pi := hpu _ _ _ _ ⟨h₂, i₂⟩ eh₂
    obtain ⟨bi, -, -⟩ := k₂ inner rfl
    obtain ⟨o₁, prepared₁, eh₁, _, _, k₁, -⟩ := hl.header inner.requested i₁
    cases o₁ with
    | Later =>
      simp [layer.Chain.Insts.Fictionet_coreLayerLayer.header, layer.header_through, eh₂,
        eh₁] at e
    | Never f =>
      cases mapped : up.LayerInst.forward_prepared_refusal prepared₂ f inner.len <;>
        simp [layer.Chain.Insts.Fictionet_coreLayerLayer.header,
          layer.header_through, eh₂, eh₁, mapped] at e
    | Now outer =>
      have po := hpl _ _ _ _ ⟨h₁, i₁⟩ eh₁
      obtain ⟨bo, -, -⟩ := k₁ outer rfl
      obtain ⟨il, eil, hil⟩ := usize_add (x := outer.len) (y := inner.least) (by omega)
      obtain ⟨len, el, hlen⟩ := usize_add (x := outer.len) (y := inner.len) (by omega)
      by_cases c : outer.least.val < il.val
      · simp [layer.Chain.Insts.Fictionet_coreLayerLayer.header, layer.header_through, eh₂, eh₁,
          eil, el, c] at e
        obtain ⟨rfl, rfl⟩ := e
        simp only; omega
      · simp [layer.Chain.Insts.Fictionet_coreLayerLayer.header, layer.header_through, eh₂, eh₁,
          eil, el, c] at e
        obtain ⟨rfl, rfl⟩ := e
        simp only; omega


end Chain

end Calls
end Machines
