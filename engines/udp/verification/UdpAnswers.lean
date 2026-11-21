import UdpLayerRefines
import Answers
import Kept

/-! # Why a settle of the UDP machine ends

`machine_answers`: the UDP machine meets core's rank law for a machine that
answers (`Machines.Answers`), as `Spec.kept`: every step and pull carries
the machine's invariant (`Reached`). The rank (`rankTiers`), in four parts:

* news: the unread deliveries of the bound endpoints. They go up unasked.
* calls: the request and the verdict waiting for IP.
* answers: the answer waiting for the application.
* rest: nothing; UDP keeps no timer.

UDP takes nothing from IP in answer to a call of its own (`reply` is
`False`): a refusal from IP stays in the seam.

The invariant is needed in one place only: a bind does not raise the news
because an endpoint that is not bound holds no delivery (`Bounded.unbound`).
A pull of a delivery lowers the news because no endpoint is bound twice.

`udp_answers` is the same law for the machine over the engine's items. -/

namespace UdpSpec

open Machines Aeneas.Std

/-- The rank on counts. -/
def natRank : Rank Nat := ⟨(· < ·), Nat.lt_wfRel.wf, Nat.lt_trans⟩

theorem natRank_le {x y : Nat} (h : x ≤ y) : natRank.le x y := Nat.lt_or_eq_of_le h

/-- What waits for IP: the request and the verdict. -/
def forIp (s : State) : Nat := filled s.pending + filled s.verdict

/-- UDP's rank. -/
def rankTiers : Tiers Shell where
  Knews := Nat
  Kcalls := Nat
  Kanswers := Nat
  Krest := Unit
  rnews := natRank
  rcalls := natRank
  ranswers := natRank
  rrest := Rank.unit
  news m := deliveries m.state
  calls m := forIp m.state
  answers m := filled m.state.answer
  rest _ := ()

/-- A command adds no delivery, in a state where no unbound endpoint holds
one. -/
theorem command_news {s s' : State} {c : Command} (h : Bounded s)
    (t : Transition s (.userStep (some c)) (.stepped true) s') : deliveries s' ≤ deliveries s := by
  cases t with
  | userBind _ _ _ _ allowed => exact (deliveries_bind h allowed).le
  | userUnbind => exact deliveries_unbind _ _
  | userSend => exact Nat.le_refl _
  | userSource => exact Nat.le_refl _
  | userMaxSizes => exact Nat.le_refl _
  | userAdvise => exact Nat.le_refl _

/-- A pull of a binding's oldest delivery takes one delivery away and
nothing else. -/
theorem userOutput_news {s : State} {b : Binding} {d : Delivery} (h : Bounded s)
    (nd : s.bound.Nodup) (oldest : (userOutput s b).1 = some d) :
    deliveries (userOutput s b).2 < deliveries s := by
  have w := drainUser_work h nd b
  rw [oldest] at w
  obtain ⟨rest, -, e⟩ := userOutput_some oldest
  rw [e] at w ⊢
  simp only [work, Observation.handsOut] at w
  omega

/-- A pull of the output for IP leaves the deliveries and the answer. -/
theorem ipOutput_keeps (s : State) :
    deliveries (ipOutput s).2 = deliveries s ∧ (ipOutput s).2.answer = s.answer := by
  simp only [ipOutput]
  split <;> exact ⟨rfl, rfl⟩

/-- A pull that gives IP an item takes one item from what waits for IP. -/
theorem ipOutput_forIp {s : State} {y : IpOutput} (hy : some y = (ipOutput s).1) :
    forIp (ipOutput s).2 < forIp s := by
  have w := drainIp_work s
  rw [← hy] at w
  obtain ⟨hd, ha⟩ := ipOutput_keeps s
  simp only [work, Observation.handsOut, hd, ha] at w
  unfold forIp
  omega

def machine_answers (c : Config) (addresses : List Address) (ip : IpServices) :
    Machines.Answers (machine c addresses ip).kept rankTiers where
  unasked x := ∃ b d, x = .delivery b d
  reply _ := False
  takeBelow h := by
    obtain ⟨rfl, rfl⟩ := Spec.Takes.ticks h.2
    exact Rank.Falls.same _ _ (by simp)
  takeAbove h := by
    obtain ⟨rfl, rfl⟩ := Spec.Takes.ticks h.2
    exact Rank.Falls.same _ _ (by simp)
  above_news := by
    intro _ now _ _ _ h
    exact Spec.Takes.le_of_inv (T := takeInput) (input := fun _ x => Action.userStep (some x))
      (room := fun m _ => userRoom m.state = true) (tick := tick) (now := now)
      (r := natRank) (μ := fun m : Shell => deliveries m.state)
      (Reached addresses ip) (fun _ => True)
      (fun i room t => Reached.takesAbove (room := fun (m : Shell) _ => userRoom m.state = true)
        (now := now) (.take room t (.done ⟨rfl, rfl⟩)) i)
      (fun i _ _ t => natRank_le (command_news i.bounded t.1))
      (fun _ t => by obtain ⟨-, rfl⟩ := t; exact Rank.le_refl _ _)
      h.2 h.1 (fun _ _ => trivial)
  below_reply _ ne all := by
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ ne
    exact (all x hx).elim
  giveUp h := by
    obtain ⟨i, g⟩ := h
    cases g with
    | answer held =>
      refine Or.inr ⟨rfl, Rank.le_refl _ _, ?_⟩
      show filled (none : Option Answer) < filled _
      rw [held]
      simp
    | delivery _ oldest => exact Or.inl (userOutput_news i.bounded i.nodup oldest)
  giveUp_unasked h un := by
    obtain ⟨i, g⟩ := h
    obtain ⟨_, _, rfl⟩ := un
    cases g with
    | delivery _ oldest => exact userOutput_news i.bounded i.nodup oldest
  giveDown := by
    intro a y a' h
    obtain ⟨-, hy, rfl⟩ := h
    obtain ⟨hd, ha⟩ := ipOutput_keeps a.state
    refine Or.inr ⟨hd, ?_, ipOutput_forIp hy⟩
    show natRank.le (filled _) (filled _)
    rw [ha]
    exact Rank.le_refl _ _

#print axioms command_news
#print axioms userOutput_news
#print axioms ipOutput_forIp
#print axioms machine_answers

end UdpSpec

namespace UdpLayerRefines

open Machines Aeneas Aeneas.Std Result
open fictionet_engine_udp UdpRefines UdpEngine
open fictionet_core.net.header fictionet_core.endpoints

/-- A rank of `A`, read on the first part of `A × T`. -/
@[reducible] def tiersOnFst {A T : Type} (t : Tiers A) : Tiers (A × T) where
  Knews := t.Knews
  Kcalls := t.Kcalls
  Kanswers := t.Kanswers
  Krest := t.Krest
  rnews := t.rnews
  rcalls := t.rcalls
  ranswers := t.ranswers
  rrest := t.rrest
  news a := t.news a.1
  calls a := t.calls a.1
  answers a := t.answers a.1
  rest a := t.rest a.1

/-- A spec that answers answers over any items its machine holds
(`Spec.over`), with the same rank read on the spec's state. -/
def answers_over {A B U W D B' U' W' D' : Type} {Sp : Spec A B U W D} {t : Tiers A}
    (c : Answers Sp.kept t) (b : B' → B) (u : U' → U) (w : W' → W) (d : D' → D) :
    Answers (Sp.over b u w d).kept (tiersOnFst (T := Trace B' U' W' D') t) where
  unasked x := c.unasked (u x)
  reply x := c.reply (b x)
  takeBelow h := c.takeBelow ⟨h.1.1, h.2.1⟩
  takeAbove h := c.takeAbove ⟨h.1.1, h.2.1⟩
  above_news h := c.above_news ⟨h.1.1, h.2.1⟩
  below_reply h ne all :=
    c.below_reply ⟨h.1.1, h.2.1⟩ (by simpa using ne) (by simpa using all)
  giveUp h := c.giveUp ⟨h.1.1, h.2.1⟩
  giveUp_unasked h un := c.giveUp_unasked ⟨h.1.1, h.2.1⟩ un
  giveDown h := c.giveDown ⟨h.1.1, h.2.1⟩

variable {P B : Type} {N M : Usize}

/-- The UDP machine of a configuration, with its invariant on every step and
pull. -/
noncomputable def udpSpecKept (bytes : B → List UdpSpec.Octet)
    (view : P → List UdpSpec.Address × UdpSpec.IpServices) (N M : Usize) (cfg : UdpCfg P) :=
  (udpSpec bytes view N M cfg).kept

/-- The UDP machine over the engine's items answers, with UDP's rank. -/
noncomputable def udp_answers (bytes : B → List UdpSpec.Octet)
    (view : P → List UdpSpec.Address × UdpSpec.IpServices) (cfg : UdpCfg P) :
    Answers (udpSpecKept bytes view N M cfg)
      (tiersOnFst (T := Trace (IpInput B) (layer.HostUp B) (Command B) (IpOutput B))
        UdpSpec.rankTiers) :=
  answers_over (UdpSpec.machine_answers _ _ _) _ _ _ _

theorem udp_laws_kept (bytes : B → List UdpSpec.Octet)
    (view : P → List UdpSpec.Address × UdpSpec.IpServices) :
    ∀ cfg, udpValid M cfg → (udpSpecKept bytes view N M cfg).Laws :=
  fun cfg v => Spec.kept_laws (udp_laws_cfg bytes view cfg v)

theorem udp_progress_kept (bytes : B → List UdpSpec.Octet)
    (view : P → List UdpSpec.Address × UdpSpec.IpServices) :
    ∀ cfg, udpValid M cfg → (udpSpecKept bytes view N M cfg).Progress :=
  fun cfg v => Spec.kept_progress (udp_progress_cfg bytes view cfg v)

/-- The translated engine refines the kept machine of each configuration,
over `RelOver` together with that machine's invariant. -/
theorem udp_refines_kept (bytes : B → List UdpSpec.Octet) (ipI : Ip P)
    (asRef : core.convert.AsRef B (Slice U8)) (hasRef : AsRefLaw asRef bytes)
    (view : P → List UdpSpec.Address × UdpSpec.IpServices) :
    ∀ cfg, udpValid M cfg →
      Refines (udpLayer ipI asRef N M) (udpSpecKept bytes view N M cfg)
        (fun s a => RelOver bytes ipI s a ∧ (udpSpec bytes view N M cfg).Inv a) :=
  fun cfg v => Refines.keeps (udp_refines_cfg bytes ipI asRef hasRef view cfg v)
    (udp_laws_cfg bytes view cfg v)

#print axioms answers_over
#print axioms udp_answers
#print axioms udp_laws_kept
#print axioms udp_progress_kept
#print axioms udp_refines_kept

end UdpLayerRefines
