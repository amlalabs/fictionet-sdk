import LayerJoin.ChainOutput
import TcpLayer.Top.Join.TooBigFrame

/-! # TCP's lesson keeps its relation

`Learns::learned` for `Tcp` (`crates/layers/tcp/src/lib.rs`) answers `too_big` and
clears it; `Takes::refused`, `Takes::held` and `Holds::release` change
nothing. So `TcpTopInvPlus`, which does not read `too_big`
(`TcpTopInvPlus.with_too_big`), is kept by `learned` with what crossed
unchanged; this gives the three facts a join with TCP above asks of the
upper layer, in the shapes of `Lessons.learned`, `HeldLessons.held` and
`JoinLessons.compat` (`crates/base/core/verification/proofs/LayerJoin`):

* `lessons_learned`: `learned` keeps the relation, its lesson is `too_big`;
* `lessons_held`: `learned` keeps `HeldOn` (TCP holds nothing, so `HeldOn`
  is the relation after a release that changes nothing);
* `lessons_compat`: a refusal kept before `learned` is kept after it.

`join_lessons` puts them together with the lower layer's `told` and
`release` into `JoinLessons` for a join with TCP directly above. -/

open Aeneas Aeneas.Std Result
open fictionet_core
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowsInvPlus

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type}

/-- TCP's lesson instance: the ICMP Too Big it took for IP. -/
abbrev tcpLearns (mem : memory.Memory M Bf Rn Rw Ow) :=
  Tcp.Insts.Fictionet_coreLayerLearnsTooBig mem

/-- `learned` answers `too_big` and clears it. -/
theorem learned_eq (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) :
    (tcpLearns mem).learned s = ok (s.too_big, { s with too_big := none }) := rfl

/-- `refused` changes nothing. -/
theorem refused_eq (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) (now : U64)
    (why : Ur) : (tcpTakes mem).refused s now why = ok s := rfl

/-- `held` answers nothing. -/
theorem held_eq (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) :
    (tcpTakes mem).held s = ok none := rfl

/-- `release` changes nothing. -/
theorem release_eq (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) (now : U64)
    (k : Option Unit) : (tcpTakes mem).HoldsInst.release s now k = ok s := rfl

variable {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize}

/-- `learned` keeps `TcpTopInvPlus`, with the log and what crossed unchanged;
its lesson is the `too_big` it held. -/
theorem learned_keeps {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h) :
    ∃ o s', (tcpLearns mem).learned s = ok (o, s') ∧ o = s.too_big ∧
      TcpTopInvPlus mem laws config key cookieKey deviceMtu s' l h :=
  ⟨_, _, learned_eq mem s, rfl, H.with_too_big none⟩

/-- **`Lessons.learned` for TCP**: `learned` keeps the relation with what
crossed unchanged, and its lesson is valid when the `too_big` it held is. -/
theorem lessons_learned {valid : fictionet_interface_datagrams.TooBig → Prop}
    {u : Tcp M Bf Rn Rw Ow} {h : List LayerEv}
    (kept : ∃ l, TcpTopInvPlus mem laws config key cookieKey deviceMtu u l h)
    (good : ∀ x, u.too_big = some x → valid x) :
    ∃ o u', (tcpLearns mem).learned u = ok (o, u') ∧
      (∃ l, TcpTopInvPlus mem laws config key cookieKey deviceMtu u' l h) ∧
      ∀ x, o = some x → valid x := by
  obtain ⟨l, H⟩ := kept
  obtain ⟨o, u', e, rfl, H'⟩ := learned_keeps H
  exact ⟨_, u', e, ⟨l, H'⟩, good⟩

/-- **`HeldLessons.held` for TCP**: `learned` keeps `HeldOn`. -/
theorem lessons_held {valid : fictionet_interface_datagrams.TooBig → Prop}
    {backU : Ur → Ab → Prop} {u : Tcp M Bf Rn Rw Ow} {h : List LayerEv} {now : U64}
    (held : HeldOn (tcpTakes mem) backU
      (fun s h => ∃ l, TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h) u h now)
    (good : ∀ x, u.too_big = some x → valid x) :
    ∃ o u', (tcpLearns mem).learned u = ok (o, u') ∧
      HeldOn (tcpTakes mem) backU
        (fun s h => ∃ l, TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h) u' h now ∧
      ∀ x, o = some x → valid x := by
  obtain ⟨s', rel, l, H⟩ := held.drop
  rw [release_eq] at rel
  obtain rfl := Result.ok_injective rel
  refine ⟨_, _, learned_eq mem u, ⟨⟨_, release_eq mem _ now none, l, H.with_too_big none⟩,
    ⟨none, held_eq mem _, fun _ e => nomatch e⟩⟩, good⟩

/-- **`JoinLessons.compat` for TCP**: a refusal whose answer keeps the
relation before `learned` keeps it after. -/
theorem lessons_compat {okT : U64 → Prop} {u u' v : Tcp M Bf Rn Rw Ow}
    {o : Option fictionet_interface_datagrams.TooBig} {h : List LayerEv} {now : U64} {why : Ur}
    (_ : okT now) (learned : (tcpLearns mem).learned u = ok (o, u'))
    (answer : (tcpTakes mem).refused u now why = ok v)
    (kept : ∃ l, TcpTopInvPlus mem laws config key cookieKey deviceMtu v l h) :
    ∃ v', (tcpTakes mem).refused u' now why = ok v' ∧
      ∃ l, TcpTopInvPlus mem laws config key cookieKey deviceMtu v' l h := by
  rw [refused_eq] at answer
  obtain rfl := Result.ok_injective answer
  rw [learned_eq] at learned
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective learned)
  obtain ⟨l, H⟩ := kept
  exact ⟨_, refused_eq mem _ now why, l, H.with_too_big none⟩

/-- **The lessons of a join with TCP directly above a layer `lo`**: TCP's
part is `lessons_learned`, `lessons_held` and `lessons_compat`; the lower
layer's part (`told`, `release`) is taken as given. -/
theorem join_lessons {L Bl₀ Rf₀ Rd₀ KL Q₀ A₀ : Type}
    {lo : layer.Takes L Bl₀ Bl Rf₀ Rf Rd Rd₀ Nr KL}
    {tells : layer.Told L fictionet_interface_datagrams.TooBig}
    {I₁ : L → List (Ev Bl₀ Bl Rd Rf Rd₀ Rf₀ Q₀ A₀ Nr) → Prop}
    {backM : Rf → Bl → Prop} {backU : Ur → Ab → Prop} {okT : U64 → Prop}
    {valid : fictionet_interface_datagrams.TooBig → Prop}
    (told : ∀ {l h now x}, okT now → I₁ l h → valid x →
      ∃ l', tells.told l now x = ok l' ∧ I₁ l' h)
    (release : ∀ {l l' h h' now x k}, okT now → HeldOn lo backM I₁ l h now →
      lo.HoldsInst.release l now k = ok l' → I₁ l' h' → valid x →
      ∃ l₁ l₂, tells.told l now x = ok l₁ ∧ lo.HoldsInst.release l₁ now k = ok l₂ ∧ I₁ l₂ h')
    (good : ∀ s l h, TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h →
      ∀ x, s.too_big = some x → valid x) :
    JoinLessons lo (tcpTakes mem) tells (tcpLearns mem) I₁
      (fun s h => ∃ l, TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
      backM backU okT valid where
  learned := fun {_ _} kept => lessons_learned kept (by
    obtain ⟨l, H⟩ := kept
    exact good _ l _ H)
  told := told
  release := release
  held := fun {_ _ _} _ held => lessons_held held (by
    obtain ⟨_, rel, l, H⟩ := held.drop
    rw [release_eq] at rel
    obtain rfl := Result.ok_injective rel
    exact good _ l _ H)
  compat := fun ok learned answer kept => lessons_compat ok learned answer kept

end TcpLayerTopJoin

#print axioms TcpLayerTopJoin.learned_keeps
#print axioms TcpLayerTopJoin.lessons_learned
#print axioms TcpLayerTopJoin.lessons_held
#print axioms TcpLayerTopJoin.lessons_compat
#print axioms TcpLayerTopJoin.join_lessons
