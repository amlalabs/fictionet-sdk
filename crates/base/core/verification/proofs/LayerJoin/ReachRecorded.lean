module
public import LayerJoin.Reach
public import LayerJoin.Recorded
public import LayerJoin.FromBelow
public import LayerJoin.ResolutionLift
public import LayerJoin.ChainIdle
@[expose] public section

/-! # The four-layer stack with the network layer's lessons recorded

`stack_reach_joined_ev` asks of the network layer `l₂` that being told what
the transports learned keeps its relation on the same history
(`Lessons.told` for `fun s h => ∃ l, Rel₂ s l h`). A network layer whose
RFC spec lowers an estimate only on a recorded event (IP told `TooBig`:
its `pathTooBig` call, `IpLayerTop.ip_told_as_call`) keeps it only with the
call and its answer appended. `stack_reach_joined_recorded` joins it by its
relation read with those lesson events taken out (`Unlessoned ci ai`,
`LayerJoin/Recorded.lean`): the network layer's own log and history keep
the call it is (each `Kept` by its RFC spec), and the records it passes
the pair are linked on its history with the lesson events taken out
(`JoinedPairRecorded`). With `ci` and `ai` picking nothing it is
`JoinedPair` (`joinedPairRecorded_none`). -/

open Aeneas Aeneas.Std Result
open fictionet_core

namespace Machines
namespace Calls

section Whole

variable {E₁ B₁ U₁ W₁ D₁ E₂ B₂ U₂ W₂ D₂ E₃ B₃ U₃ W₃ D₃ E₄ B₄ U₄ W₄ D₄ N : Type}

structure JoinedPairRecorded {Bl Ab Ab₁ Ab₂ Rq Rq₁ Rq₂ Rd Rf Rf' Ur₁ Ur₂ Q A Q₃ X₃ Q₄ X₄ : Type}
    (ci : Q → Bool) (ai : A → Bool) (r : Rfc E₁ B₁ U₁ W₁ D₁)
    (rd : Reading B₁ U₁ W₁ D₁ (Took Bl N) (Told Ab A N) (Asked Rq (layer.PairRefusal Ab Rf') Q)
      (Item Rd Rf))
    (r₃ : Rfc E₃ B₃ U₃ W₃ D₃)
    (rd₃ : Reading B₃ U₃ W₃ D₃ (Took Ab N) (Told Ab₁ X₃ N) (Asked Rq₁ Ur₁ Q₃) (Item Rq Rf'))
    (r₄ : Rfc E₄ B₄ U₄ W₄ D₄)
    (rd₄ : Reading B₄ U₄ W₄ D₄ (Took Ab N) (Told Ab₂ X₄ N) (Asked Rq₂ Ur₂ Q₄) (Item Rq Rf'))
    (num : layer.Routed Ab) (n₁ n₂ : U8) (l : List E₁)
    (h : List (Ev Bl Ab Rq (layer.PairRefusal Ab Rf') Rd Rf Q A N)) (l₃ : List E₃)
    (h₃ : List (Ev Ab Ab₁ Rq₁ Ur₁ Rq Rf' Q₃ X₃ N)) (l₄ : List E₄)
    (h₄ : List (Ev Ab Ab₂ Rq₂ Ur₂ Rq Rf' Q₄ X₄ N))
    (H : List (Ev Ab (layer.Either Ab₁ Ab₂) (layer.Either Rq₁ Rq₂) (layer.Either Ur₁ Ur₂) Rq
      (layer.PairRefusal Ab Rf') (layer.Either Q₃ Q₄) (layer.Either X₃ X₄) N)) : Prop where
  lower : Kept r rd l h
  first : Kept r₃ rd₃ l₃ h₃
  second : Kept r₄ rd₄ l₄ h₄
  linked : LinkedRecords (unlesson ci ai h) H
  merge : Merge num n₁ n₂ H h₃ h₄


/-- With nothing picked, a recorded pair join is a pair join. -/
theorem joinedPairRecorded_none {Bl Ab Ab₁ Ab₂ Rq Rq₁ Rq₂ Rd Rf Rf' Ur₁ Ur₂ Q A Q₃ X₃ Q₄ X₄ : Type}
    {r : Rfc E₁ B₁ U₁ W₁ D₁}
    {rd : Reading B₁ U₁ W₁ D₁ (Took Bl N) (Told Ab A N) (Asked Rq (layer.PairRefusal Ab Rf') Q)
      (Item Rd Rf)}
    {r₃ : Rfc E₃ B₃ U₃ W₃ D₃}
    {rd₃ : Reading B₃ U₃ W₃ D₃ (Took Ab N) (Told Ab₁ X₃ N) (Asked Rq₁ Ur₁ Q₃) (Item Rq Rf')}
    {r₄ : Rfc E₄ B₄ U₄ W₄ D₄}
    {rd₄ : Reading B₄ U₄ W₄ D₄ (Took Ab N) (Told Ab₂ X₄ N) (Asked Rq₂ Ur₂ Q₄) (Item Rq Rf')}
    {num : layer.Routed Ab} {n₁ n₂ : U8} {l : List E₁}
    {h : List (Ev Bl Ab Rq (layer.PairRefusal Ab Rf') Rd Rf Q A N)} {l₃ : List E₃}
    {h₃ : List (Ev Ab Ab₁ Rq₁ Ur₁ Rq Rf' Q₃ X₃ N)} {l₄ : List E₄}
    {h₄ : List (Ev Ab Ab₂ Rq₂ Ur₂ Rq Rf' Q₄ X₄ N)}
    {H : List (Ev Ab (layer.Either Ab₁ Ab₂) (layer.Either Rq₁ Rq₂) (layer.Either Ur₁ Ur₂) Rq
      (layer.PairRefusal Ab Rf') (layer.Either Q₃ Q₄) (layer.Either X₃ X₄) N)} :
    JoinedPairRecorded (fun _ => false) (fun _ => false) r rd r₃ rd₃ r₄ rd₄ num n₁ n₂ l h l₃ h₃ l₄ h₄ H ↔
      JoinedPair r rd r₃ rd₃ r₄ rd₄ num n₁ n₂ l h l₃ h₃ l₄ h₄ H :=
  ⟨fun j => ⟨j.lower, j.first, j.second, by simpa using j.linked, j.merge⟩,
   fun j => ⟨j.lower, j.first, j.second, by simpa using j.linked, j.merge⟩⟩

variable {L U Bl Ab Ab' Rq Rq' Rd Rf Ur Ur' Q A Q' A' N KL KU : Type}
variable {A₀ B₀ Ab₁ Ab₂ Rq₁ Rq₂ Rf' Ur₁ Ur₂ Q₃ X₃ Q₄ X₄ KA KB : Type}
variable {L₂ Ab' Rq₀ Q₂ A₂ KL₂ : Type}

/-- **The four-layer stack, nested right, with what came from below kept.**
As `stack_reach_joined_recorded`, with the network layer joined to the
pair by its invariant and `FromBelow P` of what crossed it: every record
the lowest layer hands up has `P` (`hand₁`), so every record the network
layer was given has it, and the handoff fact asked of the network layer
(`hand₂`) may use it. A transport's arrival evidence that the network
layer holds only by what came from below (TCP's IPv6 datagram on a device
of IP MTU 0 or at least 1280, RFC 8200 §5, from the link's never handing
IPv6 up on a smaller device) is so discharged in the stack's own shape. -/
theorem stack_reach_joined_below {l₁ : layer.Takes L Bl Ab Rf Ur Rq Rd N KL}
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
    {P : Ab → Prop} (hand₁ : HandsOff (fun s h => ∃ l, Rel₁ s l h) P)
    (hand₂ : HandsOff (fun s h => (∃ l, Rel₂ s l h) ∧ FromBelow P h)
      (fun x => evidenceOk ev₃ x ∧ evidenceOk ev₄ x))
    (p₂ : PadsNothing l₂ (fun t => ∃ l h, Rel₂ t l h))
    (p₃ : PadsNothing u₁ (fun t => ∃ l h, Rel₃ t l h))
    (p₄ : PadsNothing u₂ (fun t => ∃ l h, Rel₄ t l h))
    (total : ∀ x, ∃ n, num.protocol x = ok n) (hb : b₁ + (b₂ + max b₃ b₄) ≤ Usize.max)
    (fwd₃ : ∀ t f, u₁.LayerInst.forward_refusal t f = ok f)
    (fwd₄ : ∀ t f, u₂.LayerInst.forward_refusal t f = ok f)
    {ci : Q₂ → Bool} {ai : A₂ → Bool}
    {Lessoni : Type} {ti : layer.Told _ Lessoni} {rix : layer.Learns _ Lessoni} {vi : Lessoni → Prop}
    (joini : JoinLessons l₂ (pairT num u₂ u₁) ti rix
      (Unlessoned ci ai (fun s h => ∃ l, Rel₂ s l h))
      (PairInv num (fun s h => ∃ l, Rel₃ s l h) (fun s h => ∃ l, Rel₄ s l h))
      (pairBack bk₂) (pairBackUp u₃ u₄) (fun _ => True) vi)
    {Lesson : Type} {t : layer.Told _ Lesson} {rx : layer.Learns _ Lesson} {v : Lesson → Prop}
    (join : JoinLessons l₁ (chainT (pairT num u₂ u₁) l₂ ti rix) t rx
      (fun s h => ∃ l, Rel₁ s l h)
      (ChainInv l₂ (pairT num u₂ u₁)
        (fun s h => Unlessoned ci ai (fun s h => ∃ l, Rel₂ s l h) s h ∧ FromBelow P h)
        (PairInv num (fun s h => ∃ l, Rel₃ s l h) (fun s h => ∃ l, Rel₄ s l h)))
      bk₁ (pairBackUp u₃ u₄) (fun _ => True) v)
    (insideRetry : joini.Operations) (retries : join.Operations)
    (resi : JoinResolution l₂ (pairT num u₂ u₁) (fun s h => ∃ l, Rel₂ s l h)
      (PairInv num (fun s h => ∃ l, Rel₃ s l h) (fun s h => ∃ l, Rel₄ s l h)) (fun _ => True))
    (res : JoinResolution l₁ (chainT (pairT num u₂ u₁) l₂ ti rix) (fun s h => ∃ l, Rel₁ s l h)
      (ChainInv l₂ (pairT num u₂ u₁)
        (fun s h => Unlessoned ci ai (fun s h => ∃ l, Rel₂ s l h) s h ∧ FromBelow P h)
        (PairInv num (fun s h => ∃ l, Rel₃ s l h) (fun s h => ∃ l, Rel₄ s l h))) (fun _ => True))
    {s₀ s}
    (run : Reach (chainT (chainT (pairT num u₂ u₁) l₂ ti rix) l₁ t rx)
      (chainApi (L := L)
        (chainApi (L := L₂) (pairApi a₃ a₄)))
      (pairBackUp u₃ u₄) s₀ (pairSized sz₃ sz₄) s)
    (start₁ : Rel₁ s₀.lower [] []) (start₂ : Rel₂ s₀.upper.lower [] [])
    (start₃ : Rel₃ s₀.upper.upper.first [] []) (start₄ : Rel₄ s₀.upper.upper.second [] []) :
    ∃ g₁ h₁ g₂ h₂ g₃ h₃ g₄ h₄ H,
      Rel₁ s.lower g₁ h₁ ∧ Rel₂ s.upper.lower g₂ h₂ ∧ Rel₃ s.upper.upper.first g₃ h₃ ∧
      Rel₄ s.upper.upper.second g₄ h₄ ∧
      Joined r₁ rd₁ r₂ rd₂ g₁ h₁ g₂ h₂ ∧
      JoinedPairRecorded ci ai r₂ rd₂ r₃ rd₃ r₄ rd₄ num s.upper.upper.first_number s.upper.upper.second_number
        g₂ h₂ g₃ h₃ g₄ h₄ H := by
  have p₂' : PadsNothing l₂ (fun t => ∃ h,
      Unlessoned ci ai (fun s h => ∃ l, Rel₂ s l h) t h ∧ FromBelow P h) :=
    fun s prepared rq hd ⟨_, ⟨h', ⟨l, r⟩, _⟩, _⟩ e => p₂ s prepared rq hd ⟨l, h', r⟩ e
  have hand₂' : HandsOff (fun s h => Unlessoned ci ai (fun s h => ∃ l, Rel₂ s l h) s h ∧ FromBelow P h)
      (fun x => evidenceOk ev₃ x ∧ evidenceOk ev₄ x) := by
    rintro s h x ⟨⟨h', i, rfl⟩, fb⟩ mem
    exact hand₂ s h' x ⟨i, (fromBelow_unlesson ci ai h').mp fb⟩ (List.mem_of_mem_filter mem)
  have hand₁' : HandsOff (fun s h => ∃ l, Rel₁ s l h) (fun b => evidenceOk none b ∧ P b) :=
    fun s h x i mem => ⟨trivial, hand₁ s h x i mem⟩
  have hl₂ := (m₂.lawful.unlessoned (ci := ci) (ai := ai)).fromBelow (P := P)
  have ha₂ := (m₂.answers.unlessoned (ci := ci) (ai := ai)).fromBelow (P := P)
  have hp := pair_lawful (num := num) m₃.lawful m₄.lawful fwd₃ fwd₄ total
  have hap := pair_answers (num := num) m₃.lawful m₄.lawful m₃.answers m₄.answers total
  have pp := pair_padsNothing (num := num) p₃.ofRel p₄.ofRel
  have resi' := (resi.unlessoned ci ai).fromBelow (P := P)
  have hi := chain_lawful joini.fromBelow.toHeldLessons insideRetry resi' hl₂.anyUnit ha₂ hp.anyUnit pp .any (by omega) hand₂'
  have hai := chain_answers joini.fromBelow resi' hl₂ ha₂ hp hap hand₂'
  have hc := chain_lawful join.toHeldLessons retries res m₁.lawful m₁.answers hi
    (chain_padsNothing hl₂ hp (by omega) p₂' pp) .none hb hand₁'
  have ha := chain_answers join res m₁.lawful m₁.answers hi hai hand₁'
  obtain ⟨-, h₁, hI, ⟨g₁, rel₁⟩, ⟨h₂s, H, ⟨⟨h₂, ⟨g₂, rel₂⟩, hs⟩, -⟩, ⟨h₃, h₄, ⟨g₃, rel₃⟩, ⟨g₄, rel₄⟩, mg⟩, lk₂,
      eb, ev, ed, -, -, -⟩, lk₁, -⟩ :=
    hc.reach ha run (h := []) ⟨[], [], ⟨[], start₁⟩,
        ⟨[], [], ⟨⟨[], ⟨[], start₂⟩, rfl⟩, fromBelow_nil⟩, ⟨[], [], ⟨[], start₃⟩, ⟨[], start₄⟩, .nil⟩, Linked.nil,
          rfl, rfl, rfl, rfl, rfl, Or.inl rfl, KeepsDeferrals.nil⟩,
        Linked.nil, rfl, rfl, rfl, rfl, rfl, Or.inl rfl, KeepsDeferrals.nil⟩
  refine ⟨g₁, h₁, g₂, h₂, g₃, h₃, g₄, h₄, H, rel₁, rel₂, rel₃, rel₄,
    ⟨m₁.kept rel₁, m₂.kept rel₂, ⟨lk₁.up.trans (by rw [ev, ← hs, came_unlesson]), lk₁.down.trans (by rw [ed, ← hs, downs_unlesson])⟩⟩,
    m₂.kept rel₂, m₃.kept rel₃, m₄.kept rel₄, hs ▸ lk₂.records, mg⟩

/-- **The four-layer stack, nested right, the network layer's lessons
recorded.** As `stack_reach_joined_ev`, the network layer `l₂` joined by
its relation read with its lesson events (the calls `ci` picks and the
answers `ai` picks) taken out: every part's log is allowed by its own RFC
spec on what crossed it, the network layer's history included with the
calls it was told as; `l₁` and `l₂` joined; `l₂` joined to the pair on its
history with the lesson events taken out. -/
theorem stack_reach_joined_recorded {l₁ : layer.Takes L Bl Ab Rf Ur Rq Rd N KL}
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
    (hand₂ : HandsOff (fun s h => ∃ l, Rel₂ s l h) (fun x => evidenceOk ev₃ x ∧ evidenceOk ev₄ x))
    (p₂ : PadsNothing l₂ (fun t => ∃ l h, Rel₂ t l h))
    (p₃ : PadsNothing u₁ (fun t => ∃ l h, Rel₃ t l h))
    (p₄ : PadsNothing u₂ (fun t => ∃ l h, Rel₄ t l h))
    (total : ∀ x, ∃ n, num.protocol x = ok n) (hb : b₁ + (b₂ + max b₃ b₄) ≤ Usize.max)
    (fwd₃ : ∀ t f, u₁.LayerInst.forward_refusal t f = ok f)
    (fwd₄ : ∀ t f, u₂.LayerInst.forward_refusal t f = ok f)
    {ci : Q₂ → Bool} {ai : A₂ → Bool}
    {Lessoni : Type} {ti : layer.Told _ Lessoni} {rix : layer.Learns _ Lessoni} {vi : Lessoni → Prop}
    (joini : JoinLessons l₂ (pairT num u₂ u₁) ti rix
      (Unlessoned ci ai (fun s h => ∃ l, Rel₂ s l h))
      (PairInv num (fun s h => ∃ l, Rel₃ s l h) (fun s h => ∃ l, Rel₄ s l h))
      (pairBack bk₂) (pairBackUp u₃ u₄) (fun _ => True) vi)
    {Lesson : Type} {t : layer.Told _ Lesson} {rx : layer.Learns _ Lesson} {v : Lesson → Prop}
    (join : JoinLessons l₁ (chainT (pairT num u₂ u₁) l₂ ti rix) t rx
      (fun s h => ∃ l, Rel₁ s l h)
      (ChainInv l₂ (pairT num u₂ u₁) (Unlessoned ci ai (fun s h => ∃ l, Rel₂ s l h)) (PairInv num (fun s h => ∃ l, Rel₃ s l h) (fun s h => ∃ l, Rel₄ s l h)))
      bk₁ (pairBackUp u₃ u₄) (fun _ => True) v)
    (insideRetry : joini.Operations) (retries : join.Operations)
    (resi : JoinResolution l₂ (pairT num u₂ u₁) (fun s h => ∃ l, Rel₂ s l h)
      (PairInv num (fun s h => ∃ l, Rel₃ s l h) (fun s h => ∃ l, Rel₄ s l h)) (fun _ => True))
    (res : JoinResolution l₁ (chainT (pairT num u₂ u₁) l₂ ti rix) (fun s h => ∃ l, Rel₁ s l h)
      (ChainInv l₂ (pairT num u₂ u₁) (Unlessoned ci ai (fun s h => ∃ l, Rel₂ s l h))
        (PairInv num (fun s h => ∃ l, Rel₃ s l h) (fun s h => ∃ l, Rel₄ s l h))) (fun _ => True))
    {s₀ s}
    (run : Reach (chainT (chainT (pairT num u₂ u₁) l₂ ti rix) l₁ t rx)
      (chainApi (L := L)
        (chainApi (L := L₂) (pairApi a₃ a₄)))
      (pairBackUp u₃ u₄) s₀ (pairSized sz₃ sz₄) s)
    (start₁ : Rel₁ s₀.lower [] []) (start₂ : Rel₂ s₀.upper.lower [] [])
    (start₃ : Rel₃ s₀.upper.upper.first [] []) (start₄ : Rel₄ s₀.upper.upper.second [] []) :
    ∃ g₁ h₁ g₂ h₂ g₃ h₃ g₄ h₄ H,
      Rel₁ s.lower g₁ h₁ ∧ Rel₂ s.upper.lower g₂ h₂ ∧ Rel₃ s.upper.upper.first g₃ h₃ ∧
      Rel₄ s.upper.upper.second g₄ h₄ ∧
      Joined r₁ rd₁ r₂ rd₂ g₁ h₁ g₂ h₂ ∧
      JoinedPairRecorded ci ai r₂ rd₂ r₃ rd₃ r₄ rd₄ num s.upper.upper.first_number s.upper.upper.second_number
        g₂ h₂ g₃ h₃ g₄ h₄ H := by
  have E : (fun s h => Unlessoned ci ai (fun s h => ∃ l, Rel₂ s l h) s h ∧
      FromBelow (fun _ : Ab => True) h) = Unlessoned ci ai (fun s h => ∃ l, Rel₂ s l h) := by
    funext s h; simp
  have join' : JoinLessons l₁ (chainT (pairT num u₂ u₁) l₂ ti rix) t rx
      (fun s h => ∃ l, Rel₁ s l h)
      (ChainInv l₂ (pairT num u₂ u₁)
        (fun s h => Unlessoned ci ai (fun s h => ∃ l, Rel₂ s l h) s h ∧ FromBelow (fun _ : Ab => True) h)
        (PairInv num (fun s h => ∃ l, Rel₃ s l h) (fun s h => ∃ l, Rel₄ s l h)))
      bk₁ (pairBackUp u₃ u₄) (fun _ => True) v := by
    rw [E]; exact join
  have retries' : join'.Operations := by
    show JoinCalls _ _ (ChainInv l₂ (pairT num u₂ u₁)
      (fun s h => Unlessoned ci ai (fun s h => ∃ l, Rel₂ s l h) s h ∧ FromBelow (fun _ : Ab => True) h)
      (PairInv num (fun s h => ∃ l, Rel₃ s l h) (fun s h => ∃ l, Rel₄ s l h)))
    rw [E]; exact retries
  have res' : JoinResolution l₁ (chainT (pairT num u₂ u₁) l₂ ti rix) (fun s h => ∃ l, Rel₁ s l h)
      (ChainInv l₂ (pairT num u₂ u₁)
        (fun s h => Unlessoned ci ai (fun s h => ∃ l, Rel₂ s l h) s h ∧ FromBelow (fun _ : Ab => True) h)
        (PairInv num (fun s h => ∃ l, Rel₃ s l h) (fun s h => ∃ l, Rel₄ s l h))) (fun _ => True) := by
    rw [E]; exact res
  exact stack_reach_joined_below m₁ m₂ m₃ m₄ (P := fun _ => True) (fun _ _ _ _ _ => trivial)
    (fun s h x i mem => hand₂ s h x i.1 mem) p₂ p₃ p₄ total hb fwd₃ fwd₄ joini join'
    insideRetry retries' resi res' run start₁ start₂ start₃ start₄

/-- **The four-layer stack as the interface builds it, the network layer's
lessons recorded.** As `iface_reach_joined_chain_ev`, `Chain (Chain l₁ l₂)
(Pair u₁ u₂)`, with `Chain l₁ l₂` joined to the pair by its invariant read
with the lesson events (the network layer's calls `ci` picks and answers
`ai` picks) taken out: telling the chain what the transports learned is
the network layer's API call, recorded with its answer in what crossed the
network layer and the chain (`chain_told_recorded`). Every part's log is
allowed by its own RFC spec on what crossed it, the network layer's
history included with the calls it was told as; `l₁` and `l₂` joined;
`l₂` joined to the pair on its history with the lesson events taken out. -/
theorem iface_reach_joined_recorded {l₁ : layer.Takes L Bl Ab Rf Ur Rq Rd N KL}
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
    (nh₁ : ∀ t now b t', l₁.arrive t now b ≠ ok (.Held, t'))
    (total : ∀ x, ∃ n, num.protocol x = ok n) (hb : b₁ + b₂ + max b₃ b₄ ≤ Usize.max)
    (fwd₃ : ∀ t f, u₁.LayerInst.forward_refusal t f = ok f)
    (fwd₄ : ∀ t f, u₂.LayerInst.forward_refusal t f = ok f)
    {ci : Q₂ → Bool} {ai : A₂ → Bool}
    {Lessoni : Type} {ti : layer.Told _ Lessoni} {rix : layer.Learns _ Lessoni} {vi : Lessoni → Prop}
    (joini : JoinLessons l₁ l₂ ti rix
      (fun s h => ∃ l, Rel₁ s l h)
      (fun s h => ∃ l, Rel₂ s l h)
      bk₁ (pairBack bk₂) (fun _ => True) vi)
    {Lesson : Type} {t : layer.Told _ Lesson} {rx : layer.Learns _ Lesson} {v : Lesson → Prop}
    (join : JoinLessons (chainT l₂ l₁ ti rix) (pairT num u₂ u₁) t rx
      (Unlessoned ci ai (ChainInv l₁ l₂ (fun s h => ∃ l, Rel₁ s l h) (fun s h => ∃ l, Rel₂ s l h)))
      (PairInv num (fun s h => ∃ l, Rel₃ s l h) (fun s h => ∃ l, Rel₄ s l h))
      (pairBack bk₂) (pairBackUp u₃ u₄) (fun _ => True) v)
    (insideRetry : joini.Operations) (retries : join.Operations)
    (resi : JoinResolution l₁ l₂ (fun s h => ∃ l, Rel₁ s l h) (fun s h => ∃ l, Rel₂ s l h)
      (fun _ => True))
    (res : JoinResolution (chainT l₂ l₁ ti rix) (pairT num u₂ u₁)
      (ChainInv l₁ l₂ (fun s h => ∃ l, Rel₁ s l h) (fun s h => ∃ l, Rel₂ s l h))
      (PairInv num (fun s h => ∃ l, Rel₃ s l h) (fun s h => ∃ l, Rel₄ s l h)) (fun _ => True))
    {s₀ s}
    (run : Reach (chainT (pairT num u₂ u₁) (chainT l₂ l₁ ti rix) t rx)
      (chainScheduleApi (chainT l₂ l₁ ti rix) (pairT num u₂ u₁).LayerInst (chainApi (pairApi a₃ a₄)))
      (pairBackUp u₃ u₄) s₀ (pairSized sz₃ sz₄) s)
    (start₁ : Rel₁ s₀.lower.lower [] []) (start₂ : Rel₂ s₀.lower.upper [] [])
    (start₃ : Rel₃ s₀.upper.first [] []) (start₄ : Rel₄ s₀.upper.second [] []) :
    ∃ g₁ h₁ g₂ h₂ g₃ h₃ g₄ h₄ H,
      Rel₁ s.lower.lower g₁ h₁ ∧ Rel₂ s.lower.upper g₂ h₂ ∧ Rel₃ s.upper.first g₃ h₃ ∧
      Rel₄ s.upper.second g₄ h₄ ∧
      Joined r₁ rd₁ r₂ rd₂ g₁ h₁ g₂ h₂ ∧
      JoinedPairRecorded ci ai r₂ rd₂ r₃ rd₃ r₄ rd₄ num s.upper.first_number s.upper.second_number
        g₂ h₂ g₃ h₃ g₄ h₄ H := by
  have hC := chain_lawful joini.toHeldLessons insideRetry resi m₁.lawful m₁.answers m₂.lawful p₂.ofRel .none (by omega)
    (fun _ _ _ _ _ => trivial)
  have haC := chain_answers joini resi m₁.lawful m₁.answers m₂.lawful m₂.answers (fun _ _ _ _ _ => trivial)
  have hP := pair_lawful (num := num) m₃.lawful m₄.lawful fwd₃ fwd₄ total
  have haP := pair_answers (num := num) m₃.lawful m₄.lawful m₃.answers m₄.answers total
  have hc := chain_lawful join.toHeldLessons retries (res.unlessoned ci ai) hC.unlessoned.anyUnit haC.unlessoned hP.anyUnit
    (pair_padsNothing p₃.ofRel p₄.ofRel) .any hb hand.unlessoned
  have ha := chain_answers join (res.unlessoned ci ai) hC.unlessoned haC.unlessoned hP haP hand.unlessoned
  obtain ⟨_, -, H, ⟨hC', ⟨h₁, h₂, ⟨g₁, rel₁⟩, ⟨g₂, rel₂⟩, lk₁, -, -, -, eu, ea, eh₁, -, -⟩, rfl⟩,
      ⟨h₃, h₄, ⟨g₃, rel₃⟩, ⟨g₄, rel₄⟩, mg⟩, lk, -, -, -, -, -, -⟩ :=
    chain_schedule_reach hC.unlessoned hP (res.unlessoned ci ai) hc ha run (history := [])
      ⟨[], [], ⟨[], ⟨[], [], ⟨[], start₁⟩, ⟨[], start₂⟩, Linked.nil, rfl, rfl,
        rfl, rfl, rfl, Or.inl rfl, KeepsDeferrals.nil⟩, rfl⟩, ⟨[], [], ⟨[], start₃⟩, ⟨[], start₄⟩, .nil⟩, Linked.nil, rfl, rfl, rfl, rfl,
        rfl, Or.inl rfl, KeepsDeferrals.nil⟩
  refine ⟨g₁, h₁, g₂, h₂, g₃, h₃, g₄, h₄, H, rel₁, rel₂, rel₃, rel₄,
    ⟨m₁.kept rel₁, m₂.kept rel₂, lk₁.records⟩,
    ⟨m₂.kept rel₂, m₃.kept rel₃, m₄.kept rel₄, ⟨?_, ?_⟩, mg⟩⟩
  have nl : losts hC' = [] := by
    rcases eh₁ with e | ⟨⟨t, n, b, t', e⟩, -⟩
    · exact e
    · exact absurd e (nh₁ t n b t')
  · rw [← lk.up, ups_unlesson, ups_unlesson, ← eu, outs_of_losts _ nl]
  · rw [← lk.down, aboves_unlesson, aboves_unlesson, ea]

end Whole

end Calls
end Machines

#print axioms Machines.Calls.joinedPairRecorded_none
#print axioms Machines.Calls.stack_reach_joined_below
#print axioms Machines.Calls.stack_reach_joined_recorded
#print axioms Machines.Calls.iface_reach_joined_recorded
