module
public import LayerJoin.Reach
public import LayerJoin.JoinResolutionParts
@[expose] public section

/-! # An IPv6 address resolution failure, from the link to the transports

In the shape `crates/net/src/iface.rs` builds, `Chain (Chain l₁ l₂) (Pair u₁ u₂)`
(link `l₁`, IP `l₂`, TCP `u₁`, UDP `u₂`), the joins carry each resolution
event across (RFC 4861 section 7.2.2):

* every resolution failure the pair took (`.failed t`, so every one UDP
  took) is one IP handed up (`.failedUp t`): the outer `Linked.failed` and
  the network chain's `KeepsDeferrals.failed`;
* every resolution the pair recorded an output waiting on (`.waiting t`, so
  every one UDP recorded) is one the network chain answered, and so one the
  link answered (`.resolving t`): the outer `Linked.waiting`, the network
  chain's `KeepsDeferrals.resolving`, and IP answering none.

What the events mean in each layer is that layer's own obligation, named as
in the shape (`resolution-failure-shape.md`) and taken here as hypotheses:

* `ipFailedFrom` (IP, `IpFailedFrom`): every `.failedUp t` in IP's history
  follows a record taken from below whose resolution token is `t`
  (`unreach b = some t`: `b` is `ToIp::Unreachable u` with
  `u.resolution = t`);
* `ipAnswersNone` (IP): IP answers no resolution (`Ip::resolving_v6` keeps
  the trait default), so its history has no `.resolving` event;
* `linkResolves` (Link, `LinkResolves`): each `.resolving t` the link
  recorded answered a request whose next hop's resolution is the open
  episode `t`;
* `linkFailed` (Link): a record the link handed up whose resolution token is
  `t` is the failure of episode `t`.

The calls that carry the events are each layer's own facts too, so the
outer join's `JoinResolution` is built here (`JoinResolution.pairUpperResolving`):

* `ipTakeFailed`, `ipResolving` (IP): `take_failed_v6` and `resolving_v6`
  keep IP's invariant with what they answered recorded; the network chain
  hands up IP's failures (`chain_take_failed`) and answers a resolution as
  IP or the link does (`chain_resolving`, with the inner join's `resi`);
* `tcpFailed`, `udpFailed`: each transport takes a failure (`failed_v6`)
  keeping its invariant; the pair gives it to both (`pair_failed_v6`);
* `tcpWaiting`, `udpWaiting`: a transport whose `prepare` offered an output
  records it as waiting on the resolution (`waiting_for_v6`) and then defers
  it; the pair sends both calls to the transport whose turn it is, the one
  that offered the output (`pair_prepare_chosen`).

`iface_resolution_failure` then says: for every `.failed t` UDP took, the
link handed up a record with resolution token `t` (taken by IP before IP
handed the failure up), which is the failure of episode `t`; and for every
`.waiting t` UDP recorded, the link's own history answered `.resolving t`,
the open resolution of that request's next hop. -/

open Aeneas Aeneas.Std Result
open fictionet_core

namespace Machines
namespace Calls

section Lists

variable {Bl Ab Rq Ur Rd Rf Q A N : Type}

/-- A token handed up as failed is at some point of the history. -/
theorem failedUps_split {h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)} {t : Nat} (m : t ∈ failedUps h) :
    ∃ h₀ h', h = h₀ ++ Ev.failedUp t :: h' := by
  unfold failedUps at m
  obtain ⟨e, he, ee⟩ := List.mem_filterMap.mp m
  cases e <;> simp at ee
  subst ee
  exact List.append_of_mem he

/-- A token answered as resolving is at some point of the history. -/
theorem resolvings_split {h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)} {t : Nat} (m : t ∈ resolvings h) :
    ∃ h₀ h', h = h₀ ++ Ev.resolving t :: h' := by
  unfold resolvings at m
  obtain ⟨e, he, ee⟩ := List.mem_filterMap.mp m
  cases e <;> simp at ee
  subst ee
  exact List.append_of_mem he

/-- A record taken from below came from below. -/
theorem below_mem_came {h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)} {b : Bl} (m : Ev.below b ∈ h) :
    Took.record b ∈ came h := by
  unfold came
  exact List.mem_filterMap.mpr ⟨_, m, rfl⟩

end Lists

/-- What the left side of an interleaving holds, the whole holds. -/
theorem Interleave.mem_left {α : Type} {xs ys zs : List α} (i : Interleave xs ys zs) {x : α}
    (m : x ∈ ys) : x ∈ xs := by
  induction i with
  | nil => exact m
  | left y _ ih =>
    rcases List.mem_cons.mp m with rfl | m
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih m)
  | right y _ ih => exact List.mem_cons_of_mem _ (ih m)

/-- What the right side of an interleaving holds, the whole holds. -/
theorem Interleave.mem_right {α : Type} {xs ys zs : List α} (i : Interleave xs ys zs) {x : α}
    (m : x ∈ zs) : x ∈ xs := by
  induction i with
  | nil => exact m
  | left y _ ih => exact List.mem_cons_of_mem _ (ih m)
  | right y _ ih =>
    rcases List.mem_cons.mp m with rfl | m
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih m)

section Whole

variable {E₁ B₁ U₁ W₁ D₁ E₂ B₂ U₂ W₂ D₂ E₃ B₃ U₃ W₃ D₃ E₄ B₄ U₄ W₄ D₄ N : Type}
variable {L U Bl Ab Ab' Rq Rq' Rd Rf Ur Ur' Q A Q' A' N KL KU : Type}
variable {A₀ B₀ Ab₁ Ab₂ Rq₁ Rq₂ Rf' Ur₁ Ur₂ Q₃ X₃ Q₄ X₄ KA KB : Type}
variable {L₂ Ab' Rq₀ Q₂ A₂ KL₂ : Type}

/-- **An IPv6 address resolution failure UDP takes is a real failure of the
resolution its datagram waited on** (RFC 4861 section 7.2.2), in the shape
`Chain (Chain l₁ l₂) (Pair u₁ u₂)`: in every state the calls bring the
stack to, from layers just built, for every `.failed t` UDP (`u₂`) took, IP
(`l₂`) handed up `.failedUp t` after taking from the link (`l₁`) a record
`b` the link handed up with `unreach b = some t`, the failure of episode
`t` (`LinkFailed`); and for every `.waiting t` UDP recorded, the link
answered `.resolving t`, the open resolution of the request's next hop
(`LinkResolves`). The same holds of TCP (`u₁`) and of the pair. -/
theorem iface_resolution_failure {l₁ : layer.Takes L Bl Ab Rf Ur Rq Rd N KL}
    {l₂ : layer.Takes L₂ Ab Ab' Ur (layer.PairRefusal Ab' Rf') Rq₀ Rq N KL₂}
    {u₁ : layer.Takes A₀ Ab' Ab₁ Rf' Ur₁ Rq₁ Rq₀ N KA} {u₂ : layer.Takes B₀ Ab' Ab₂ Rf' Ur₂ Rq₂ Rq₀ N KB}
    {api₁ : Api L Q A} {api₂ : Api L₂ Q₂ A₂} {a₃ : Api A₀ Q₃ X₃} {a₄ : Api B₀ Q₄ X₄}
    {num : layer.Routed Ab'}
    {r₁ : Rfc E₁ B₁ U₁ W₁ D₁}
    {rd₁ : Reading B₁ U₁ W₁ D₁ (Took Bl N) (Told Ab A N) (Asked Rq Ur Q) (Item Rd Rf)}
    {r₂ : Rfc E₂ B₂ U₂ W₂ D₂}
    {rd₂ : Reading B₂ U₂ W₂ D₂ (Took Ab N) (Told Ab' A₂ N) (Asked Rq₀ (layer.PairRefusal Ab' Rf') Q₂)
      (Item Rq Ur)}
    {r₃ : Rfc E₃ B₃ U₃ W₃ D₃}
    {rd₃ : Reading B₃ U₃ W₃ D₃ (Took Ab' N) (Told Ab₁ X₃ N) (Asked Rq₁ Ur₁ Q₃) (Item Rq₀ Rf')}
    {r₄ : Rfc E₄ B₄ U₄ W₄ D₄}
    {rd₄ : Reading B₄ U₄ W₄ D₄ (Took Ab' N) (Told Ab₂ X₄ N) (Asked Rq₂ Ur₂ Q₄) (Item Rq₀ Rf')}
    {b₁ b₂ b₃ b₄ : Nat} {back : Rf → Bl → Prop} {bk₁ : Ur → Ab → Prop} {bk₂ : Rf' → Ab' → Prop}
    {u₃ : Ur₁ → Ab₁ → Prop} {u₄ : Ur₂ → Ab₂ → Prop}
    {Rel₁ : L → List E₁ → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop}
    {Rel₂ : L₂ → List E₂ → List (Ev Ab Ab' Rq₀ (layer.PairRefusal Ab' Rf') Rq Ur Q₂ A₂ N) → Prop}
    {Rel₃ : A₀ → List E₃ → List (Ev Ab' Ab₁ Rq₁ Ur₁ Rq₀ Rf' Q₃ X₃ N) → Prop}
    {Rel₄ : B₀ → List E₄ → List (Ev Ab' Ab₂ Rq₂ Ur₂ Rq₀ Rf' Q₄ X₄ N) → Prop}
    {sz₃ : Rq₁ → Nat → Prop} {sz₄ : Rq₂ → Nat → Prop} {sz₂ : Rq₀ → Nat → Prop}
    {sz₁ : Rq → Nat → Prop} {sz₀ : Rd → Nat → Prop}
    {al₁ al₂ al₃ al₄ : Bool} {fills : Option (Rq₀ → Nat)}
    (m₁ : MeetsRfc l₁ api₁ r₁ rd₁ b₁ back bk₁ Rel₁ sz₁ sz₀ al₁)
    (m₂ : MeetsRfc l₂ api₂ r₂ rd₂ b₂ bk₁ (pairBack bk₂) Rel₂ sz₂ sz₁ al₂ none fills)
    {ev₃ ev₄ : Option (Ab' → Prop)}
    (m₃ : MeetsRfc u₁ a₃ r₃ rd₃ b₃ bk₂ u₃ Rel₃ sz₃ sz₂ al₃ ev₃)
    (m₄ : MeetsRfc u₂ a₄ r₄ rd₄ b₄ bk₂ u₄ Rel₄ sz₄ sz₂ al₄ ev₄)
    (hand : HandsOff (ChainInv l₁ l₂ (fun s h => ∃ l, Rel₁ s l h) (fun s h => ∃ l, Rel₂ s l h))
      (fun x => evidenceOk ev₃ x ∧ evidenceOk ev₄ x))
    (p₂ : PadsNothing l₂ (fun t => ∃ l h, Rel₂ t l h))
    (p₃ : PadsNothing u₁ (fun t => ∃ l h, Rel₃ t l h))
    (p₄ : PadsNothing u₂ (fun t => ∃ l h, Rel₄ t l h))
    (total : ∀ x, ∃ n, num.protocol x = ok n) (hb : b₁ + b₂ + max b₃ b₄ ≤ Usize.max)
    (fwd₃ : ∀ t f, u₁.LayerInst.forward_refusal t f = ok f)
    (fwd₄ : ∀ t f, u₂.LayerInst.forward_refusal t f = ok f)
    {Lessoni : Type} {ti : layer.Told _ Lessoni} {rix : layer.Learns _ Lessoni} {vi : Lessoni → Prop}
    (joini : JoinLessons l₁ l₂ ti rix
      (fun s h => ∃ l, Rel₁ s l h)
      (fun s h => ∃ l, Rel₂ s l h)
      bk₁ (pairBack bk₂) (fun _ => True) vi)
    {Lesson : Type} {t : layer.Told _ Lesson} {rx : layer.Learns _ Lesson} {v : Lesson → Prop}
    (join : JoinLessons (chainT l₂ l₁ ti rix) (pairT num u₂ u₁) t rx
      (ChainInv l₁ l₂ (fun s h => ∃ l, Rel₁ s l h) (fun s h => ∃ l, Rel₂ s l h))
      (PairInv num (fun s h => ∃ l, Rel₃ s l h) (fun s h => ∃ l, Rel₄ s l h))
      (pairBack bk₂) (pairBackUp u₃ u₄) (fun _ => True) v)
    (insideRetry : joini.Operations) (retries : join.Operations)
    (resi : JoinResolution l₁ l₂ (fun s h => ∃ l, Rel₁ s l h) (fun s h => ∃ l, Rel₂ s l h)
      (fun _ => True))
    (ipTakeFailed : ∀ {s h}, (∃ l, Rel₂ s l h) → ∃ o s',
      l₂.LayerInst.take_failed_v6 s = ok (o, s') ∧
        ∃ l, Rel₂ s' l (h ++ o.toList.map fun t => Ev.failedUp t.val))
    (ipResolving : ∀ {s h} (q : Rq₀), (∃ l, Rel₂ s l h) → ∃ o s',
      l₂.LayerInst.resolving_v6 s q = ok (o, s') ∧
        ∃ l, Rel₂ s' l (h ++ o.toList.map fun t => Ev.resolving t.val))
    (tcpFailed : ∀ {l l' g a h} (now : U64) (t : U128),
      ChainInv l₁ l₂ (fun s h => ∃ l, Rel₁ s l h) (fun s h => ∃ l, Rel₂ s l h) l g →
      (chainT l₂ l₁ ti rix).LayerInst.take_failed_v6 l = ok (some t, l') → True →
      (∃ l, Rel₃ a l h) → ∃ a',
      u₁.LayerInst.failed_v6 a now t = ok a' ∧ ∃ l, Rel₃ a' l (h ++ [.failed t.val]))
    (udpFailed : ∀ {l l' g b h} (now : U64) (t : U128),
      ChainInv l₁ l₂ (fun s h => ∃ l, Rel₁ s l h) (fun s h => ∃ l, Rel₂ s l h) l g →
      (chainT l₂ l₁ ti rix).LayerInst.take_failed_v6 l = ok (some t, l') → True →
      (∃ l, Rel₄ b l h) → ∃ b',
      u₂.LayerInst.failed_v6 b now t = ok b' ∧ ∃ l, Rel₄ b' l (h ++ [.failed t.val]))
    (tcpWaiting : ∀ {l l' g a₀ h₀ a h a' now hd} (t : U128),
      ChainInv l₁ l₂ (fun s h => ∃ l, Rel₁ s l h) (fun s h => ∃ l, Rel₂ s l h) l g →
      (chainT l₂ l₁ ti rix).LayerInst.resolving_v6 l hd.requested = ok (some t, l') →
      (∃ l, Rel₃ a₀ l h₀) →
      u₁.LayerInst.prepare a₀ now = ok (some hd, a) → (∃ l, Rel₃ a l h) →
      u₁.LayerInst.deferred a now = ok a' → ∃ w d,
        u₁.LayerInst.waiting_for_v6 a t = ok w ∧ u₁.LayerInst.deferred w now = ok d ∧
        ∃ l, Rel₃ d l (h ++ [Ev.waiting t.val, Ev.deferred (callTime now)]))
    (udpWaiting : ∀ {l l' g b₀ h₀ b h b' now hd} (t : U128),
      ChainInv l₁ l₂ (fun s h => ∃ l, Rel₁ s l h) (fun s h => ∃ l, Rel₂ s l h) l g →
      (chainT l₂ l₁ ti rix).LayerInst.resolving_v6 l hd.requested = ok (some t, l') →
      (∃ l, Rel₄ b₀ l h₀) →
      u₂.LayerInst.prepare b₀ now = ok (some hd, b) → (∃ l, Rel₄ b l h) →
      u₂.LayerInst.deferred b now = ok b' → ∃ w d,
        u₂.LayerInst.waiting_for_v6 b t = ok w ∧ u₂.LayerInst.deferred w now = ok d ∧
        ∃ l, Rel₄ d l (h ++ [Ev.waiting t.val, Ev.deferred (callTime now)]))
    {s₀ s}
    (run : Reach (chainT (pairT num u₂ u₁) (chainT l₂ l₁ ti rix) t rx)
      (chainApi (L := layer.Chain L L₂ Rq₀ Rq N) (pairApi a₃ a₄))
      (pairBackUp u₃ u₄) s₀ (pairSized sz₃ sz₄) s)
    (start₁ : Rel₁ s₀.lower.lower [] []) (start₂ : Rel₂ s₀.lower.upper [] [])
    (start₃ : Rel₃ s₀.upper.first [] []) (start₄ : Rel₄ s₀.upper.second [] [])
    (unreach : Ab → Option Nat)
    (LinkResolves : List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Nat → Prop)
    (LinkFailed : List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Nat → Prop)
    (ipFailedFrom : ∀ s g h, Rel₂ s g h → ∀ h₀ t h', h = h₀ ++ Ev.failedUp t :: h' →
      ∃ b, Ev.below b ∈ h₀ ∧ unreach b = some t)
    (ipAnswersNone : ∀ s g h, Rel₂ s g h → resolvings h = [])
    (linkResolves : ∀ s g h, Rel₁ s g h → ∀ h₀ t h', h = h₀ ++ Ev.resolving t :: h' →
      LinkResolves h₀ t)
    (linkFailed : ∀ s g h, Rel₁ s g h → ∀ b t, Told.record b ∈ ups h → unreach b = some t →
      LinkFailed h t) :
    ∃ g₁ h₁ g₂ h₂ g₃ h₃ g₄ h₄, ∃ H : List (Ev Ab' (layer.Either Ab₁ Ab₂) (layer.Either Rq₁ Rq₂)
        (layer.Either Ur₁ Ur₂) Rq₀ (layer.PairRefusal Ab' Rf') (layer.Either Q₃ Q₄) (layer.Either X₃ X₄) N),
      Rel₁ s.lower.lower g₁ h₁ ∧ Rel₂ s.lower.upper g₂ h₂ ∧ Rel₃ s.upper.first g₃ h₃ ∧
      Rel₄ s.upper.second g₄ h₄ ∧
      faileds H = faileds h₃ ∧ faileds H = faileds h₄ ∧
      waitings h₃ ⊆ waitings H ∧ waitings h₄ ⊆ waitings H ∧
      (∀ t ∈ faileds H, t ∈ failedUps h₂ ∧ ∃ b, Told.record b ∈ ups h₁ ∧ unreach b = some t ∧
        LinkFailed h₁ t) ∧
      (∀ t ∈ waitings H, ∃ h₀ h', h₁ = h₀ ++ Ev.resolving t :: h' ∧ LinkResolves h₀ t) := by
  have hC := chain_lawful joini.toHeldLessons insideRetry resi m₁.lawful m₁.answers m₂.lawful p₂.ofRel .none (by omega)
    (fun _ _ _ _ _ => trivial)
  have haC := chain_answers joini resi m₁.lawful m₁.answers m₂.lawful m₂.answers (fun _ _ _ _ _ => trivial)
  have hP := pair_lawful (num := num) m₃.lawful m₄.lawful fwd₃ fwd₄ total
  -- The outer join's resolution facts, from each layer's: the network chain
  -- hands up IP's failures and answers as IP or the link does; the pair
  -- gives a failure to both transports and records a waiting output in the
  -- one whose turn it is.
  have res : JoinResolution (chainT l₂ l₁ ti rix) (pairT num u₂ u₁)
      (ChainInv l₁ l₂ (fun s h => ∃ l, Rel₁ s l h) (fun s h => ∃ l, Rel₂ s l h))
      (PairInv num (fun s h => ∃ l, Rel₃ s l h) (fun s h => ∃ l, Rel₄ s l h)) (fun _ => True) :=
    JoinResolution.pairUpperResolving
      (fun i => chain_take_failed ipTakeFailed i)
      (fun q i => chain_resolving m₂.lawful resi.resolving ipResolving q i)
      tcpFailed udpFailed (fun t i e _ => tcpWaiting t i e) (fun t i e _ => udpWaiting t i e)
  have haP := pair_answers (num := num) m₃.lawful m₄.lawful m₃.answers m₄.answers total
  have hc := chain_lawful join.toHeldLessons retries res hC.anyUnit haC hP.anyUnit (pair_padsNothing p₃.ofRel p₄.ofRel) .any hb
    hand
  have ha := chain_answers join res hC haC hP haP hand
  obtain ⟨_, hC', H, ⟨h₁, h₂, ⟨g₁, rel₁⟩, ⟨g₂, rel₂⟩, lk₁, -, -, -, -, -, -, dk₁⟩,
      ⟨h₃, h₄, ⟨g₃, rel₃⟩, ⟨g₄, rel₄⟩, mg⟩, lk, -⟩ :=
    hc.reach ha run (h := []) ⟨[], [], ⟨[], [], ⟨[], start₁⟩, ⟨[], start₂⟩, Linked.nil, rfl, rfl,
        rfl, rfl, rfl, Or.inl rfl, KeepsDeferrals.nil⟩, ⟨[], [], ⟨[], start₃⟩, ⟨[], start₄⟩, .nil⟩, Linked.nil, rfl, rfl, rfl, rfl,
        rfl, Or.inl rfl, KeepsDeferrals.nil⟩
  have ef : faileds H = failedUps h₂ := lk.failed.symm.trans dk₁.failed
  have ew : waitings H ⊆ resolvings h₁ := by
    intro t m
    have := dk₁.resolving (lk.waiting m)
    rw [ipAnswersNone _ _ _ rel₂, List.append_nil] at this
    exact this
  have wi := mg.waitings_interleave
  refine ⟨g₁, h₁, g₂, h₂, g₃, h₃, g₄, h₄, H, rel₁, rel₂, rel₃, rel₄, mg.faileds_first,
    mg.faileds_second, ?_, ?_, ?_, ?_⟩
  · exact fun t m => wi.mem_left m
  · exact fun t m => wi.mem_right m
  · intro t m
    rw [ef] at m
    refine ⟨m, ?_⟩
    obtain ⟨h₀, h', rfl⟩ := failedUps_split m
    obtain ⟨b, mb, eb⟩ := ipFailedFrom _ _ _ rel₂ h₀ t h' rfl
    have mu : Told.record b ∈ ups h₁ := by
      rw [lk₁.up]
      exact List.mem_map.mpr ⟨_, below_mem_came (List.mem_append_left _ mb), rfl⟩
    exact ⟨b, mu, eb, linkFailed _ _ _ rel₁ b t mu eb⟩
  · intro t m
    obtain ⟨h₀, h', e⟩ := resolvings_split (ew m)
    exact ⟨h₀, h', e, linkResolves _ _ _ rel₁ h₀ t h' e⟩

end Whole

end Calls
end Machines

#print axioms Machines.Calls.iface_resolution_failure
