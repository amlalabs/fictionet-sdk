import StackProofs.Lemmas.Driven.Bridges
import StackProofs.Lemmas.Driven.Vars
import StackProofs.Lemmas.Driven.Up
import StackProofs.Lemmas.Driven.LinkDue
import StackProofs.Effect.Stack.DrainLinkUpLoop
import StackProofs.Effect.Stack.DrainLinkUp
import StackProofs.Effect.Ingress.DeliverLinkUpNotice
import StackProofs.Effect.Ingress.LinkNoticeIsUnreachable

/-! # `drain_link_up` in the driven steps

`Stack::drain_link_up` (`stack/src/lib.rs:893`) pulls the link's notices at
the stack's time and gives each to IP, which answers `Done`, until the link
hands nothing up; then it sets the stack's link deadline. `maintenance` and
`prepare_link` call it.

* `drain_run_keeps`: along a run of its loop (`StackEffect.DrainRun`), the
  link and IP keep their relations, the link's log grown by its pulls'
  events and IP's by its arrivals', each notice the link handed up taken
  by IP (or left offered), at the call's clock (`Joins.linkUp`); what
  `Own` reads moves only as `LinkKeeps` and `IpKeeps` allow; and any fact
  `P` of the link that its pulls keep is kept (`prepare_link` carries the
  frame it planned through the pulls, `PullKeepsPlan`).
* `drain_returns`: from related link and IP the loop ends (`PullsEnd`) and
  IP answers `Done` to each notice (`pulls_notices`, `takes_notices`).
* `drain_link_up_run`: `drain_link_up` is its loop, then `sync_link_due`. -/

open Aeneas Aeneas.Std Result
open fictionet_stack
open Machines Machines.Calls

set_option autoImplicit false

namespace StackDriven

variable {R MB : Usize}

variable {E₁ E₂ Q₂ A₂ B₁ U₁ W₁ D₁ B₂ U₂ W₂ D₂ Q₃ X₃ Q₄ X₄ : Type}
  {r₁ : Rfc E₁ B₁ U₁ W₁ D₁} {r₂ : Rfc E₂ B₂ U₂ W₂ D₂}
  {rd₁ : Reading B₁ U₁ W₁ D₁ (Took Frame Refusal)
    (Told ToIp fictionet_interface_packets.LinkAnswer Refusal)
    (Asked LinkReq fictionet_interface_packets.Taken fictionet_interface_packets.LinkCall)
    (Item Device Device)}
  {rd₂ : Reading B₂ U₂ W₂ D₂ (Took ToIp Refusal) (Told IpUp A₂ Refusal)
    (Asked IpReq (fictionet_core.layer.PairRefusal IpUp Unreachable) Q₂)
    (Item LinkReq fictionet_interface_packets.Taken)}
  {ipApi : Api (IpState R MB) Q₂ A₂}
  {b₁ b₂ : Nat} {back : Device → Frame → Prop} {bk₁ : fictionet_interface_packets.Taken → ToIp → Prop}
  {bk₂ : Unreachable → IpUp → Prop} {sz₀ : Device → Nat → Prop} {sz₁ : LinkReq → Nat → Prop}
  {sz₂ : IpReq → Nat → Prop}
  {Rel₁ : LinkState → List E₁ → List LinkH → Prop}
  {Rel₂ : (IpState R MB) → List E₂ → List (IpEv Q₂ A₂) → Prop}

/-- `deliver_link_up_notice` answering `true`: IP's `arrive` answered
`Done`. -/
theorem arrive_of_deliver {i i₁ : (IpState R MB)} {now : U64} {x : fictionet_interface_packets.ToIp (Slice U8)}
    (h : deliver_link_up_notice i now x = ok (true, i₁)) : (ipTakes R MB).arrive i now x = ok (.Done, i₁) := by
  rw [StackEffect.deliver_link_up_notice_eq] at h
  obtain ⟨⟨a, i'⟩, ha, h⟩ := Library.bind_ok_inv h
  cases a with
  | Done =>
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj h
    exact ha
  | Up _ => cases (Library.ok_pair_inj h).1
  | Held => cases (Library.ok_pair_inj h).1
  | Refused _ => cases (Library.ok_pair_inj h).1

/-- IP's `arrive` answering `Done`: `deliver_link_up_notice` answers
`true`. -/
theorem deliver_of_arrive {i i₁ : (IpState R MB)} {now : U64} {x : fictionet_interface_packets.ToIp (Slice U8)}
    (h : (ipTakes R MB).arrive i now x = ok (.Done, i₁)) : deliver_link_up_notice i now x = ok (true, i₁) := by
  rw [StackEffect.deliver_link_up_notice_eq]
  have h' : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
      (ipMem R MB) i now x = ok (.Done, i₁) := h
  rw [h']
  simp

/-- **The link and IP along a run of `drain_link_up`'s loop.** -/
theorem drain_run_keeps
    (hl : Machines.Calls.MeetsRfc linkTakes linkApi r₁ rd₁ b₁ back bk₁ Rel₁ sz₁ sz₀)
    (hi : Machines.Calls.MeetsRfc (ipTakes R MB) ipApi r₂ rd₂ b₂ bk₁ (pairBack bk₂) Rel₂ sz₂ sz₁)
    (lo : LinkOwn r₁ Rel₁) (io : IpOwn r₂ Rel₂) {T : U64}
    (P : LinkState → List E₁ → List LinkH → Prop)
    (hP : ∀ {s l h p s' es}, P s l h → Rel₁ s l h → linkTakes.pull s T = ok (p, s') →
      Rel₁ s' (l ++ es) (h ++ pulled p) → r₁.At (r₁.clock l T) es → P s' (l ++ es) (h ++ pulled p))
    {l : LinkState} {i : (IpState R MB)} {b : Bool} {r : LinkState × (IpState R MB) × Bool}
    (run : StackEffect.DrainRun T l i b r) :
    ∀ {g₁ : List E₁} {g₂ : List E₂} {l₁ : List E₁} {l₂ : List E₂} {h₁ : List LinkH}
      {h₂ : List (IpEv Q₂ A₂)} {hp : List (TransEv Q₃ X₃ Q₄ X₄)} {h₃ : List (TcpEv Q₃ X₃)}
      {h₄ : List (UdpEv Q₄ X₄)} {H : List (DrivenEv Q₃ X₃ Q₄ X₄)},
      Holds Rel₁ r₁ g₁ T l l₁ h₁ → Holds Rel₂ r₂ g₂ T i l₂ h₂ →
      Joins upRouted fictionet_layer_tcp.PROTOCOL fictionet_layer_udp.PROTOCOL h₁ h₂ hp h₃ h₄ H →
      P l l₁ h₁ →
      ∃ (l₁' : List E₁) (l₂' : List E₂) (h₁' : List LinkH) (h₂' : List (IpEv Q₂ A₂)),
        Holds Rel₁ r₁ g₁ T r.1 l₁' h₁' ∧ Holds Rel₂ r₂ g₂ T r.2.1 l₂' h₂' ∧
        Joins upRouted fictionet_layer_tcp.PROTOCOL fictionet_layer_udp.PROTOCOL h₁' h₂' hp h₃ h₄ H ∧
        P r.1 l₁' h₁' ∧ LinkKeeps l r.1 T ∧ IpKeeps i r.2.1 T := by
  induction run with
  | @stop l l₁ i b p pull none =>
    intro g₁ g₂ m₁ m₂ h₁ h₂ hp h₃ h₄ H o₁ o₂ j hpP
    obtain ⟨p', s', es, e, o₁', at'⟩ := holds_pull hl o₁
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (pull.symm.trans e)
    have lk := lo.holds o₁ o₁'
    have pp := hP hpP o₁.1 e o₁'.1 at'
    cases p with
    | Up x => exact absurd rfl (none x)
    | Taken =>
      exact ⟨_, _, _, _, o₁', o₂, by simpa [pulled] using j, pp, lk, IpKeeps.refl _ _⟩
    | Nothing =>
      exact ⟨_, _, _, _, o₁', o₂, by simpa [pulled] using j, pp, lk, IpKeeps.refl _ _⟩
  | @up l l₁ i i₁ b b₁ r x pull unreachable done rest ih =>
    intro g₁ g₂ m₁ m₂ h₁ h₂ hp h₃ h₄ H o₁ o₂ j hpP
    obtain ⟨p', s', es, e, o₁', at'⟩ := holds_pull hl o₁
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (pull.symm.trans e)
    have lk := lo.holds o₁ o₁'
    have pp := hP hpP o₁.1 e o₁'.1 at'
    have harr := arrive_of_deliver done
    obtain ⟨es₂, o₂' | o₂'⟩ := holds_arrive_done hi o₂ harr
    · obtain ⟨n₁, n₂, k₁, k₂, q₁, q₂, j', p', lk', ik'⟩ := ih o₁' o₂' (j.linkUp x) pp
      exact ⟨n₁, n₂, k₁, k₂, q₁, q₂, j', p', lk.trans lk', (io.holds o₂ o₂').trans ik'⟩
    · obtain ⟨n₁, n₂, k₁, k₂, q₁, q₂, j', p', lk', ik'⟩ := ih o₁' o₂' (j.linkUpOffered x) pp
      exact ⟨n₁, n₂, k₁, k₂, q₁, q₂, j', p', lk.trans lk', (io.holds o₂ o₂').trans ik'⟩

/-- **`drain_link_up`'s loop returns** from related link and IP. -/
theorem drain_returns
    (hl : Machines.Calls.MeetsRfc linkTakes linkApi r₁ rd₁ b₁ back bk₁ Rel₁ sz₁ sz₀)
    (hi : Machines.Calls.MeetsRfc (ipTakes R MB) ipApi r₂ rd₂ b₂ bk₁ (pairBack bk₂) Rel₂ sz₂ sz₁)
    (ends : PullsEnd Rel₁) (T : U64) :
    ∀ {l : LinkState} {i : (IpState R MB)} {l₁ : List E₁} {h₁ : List LinkH} {l₂ : List E₂}
      {h₂ : List (IpEv Q₂ A₂)} (b : Bool), Rel₁ l l₁ h₁ → Rel₂ i l₂ h₂ →
      ∃ r, StackEffect.DrainRun T l i b r := by
  obtain ⟨μ, hμ⟩ := ends
  intro l i l₁ h₁ l₂ h₂ b rel₁ rel₂
  suffices key : ∀ (n : Nat) (l : LinkState) (i : (IpState R MB)) (l₁ : List E₁) (h₁ : List LinkH)
      (l₂ : List E₂) (h₂ : List (IpEv Q₂ A₂)) (b : Bool), μ T l < n → Rel₁ l l₁ h₁ → Rel₂ i l₂ h₂ →
      ∃ r, StackEffect.DrainRun T l i b r from
    key _ l i l₁ h₁ l₂ h₂ b (Nat.lt_succ_self _) rel₁ rel₂
  intro n
  induction n with
  | zero => intro l i l₁ h₁ l₂ h₂ b hlt; omega
  | succ n ih =>
    intro l i l₁ h₁ l₂ h₂ b hlt rel₁ rel₂
    obtain ⟨p, l', es, e, rel₁', -, -, -⟩ := hl.pull T rel₁
    cases p with
    | Up x =>
      obtain ⟨a, i', ea, -, branch⟩ := hi.arrive T x rel₂
      have hdone := takes_notices T rel₂ (pulls_notices T rel₁ e) ea
      subst hdone
      have rel₂' : ∃ m₂ k₂, Rel₂ i' m₂ k₂ := by
        rcases branch with ⟨es₂, rel, -⟩ | ⟨-, -, -, es₂, rel, -⟩
        · exact ⟨_, _, rel (by simp)⟩
        · exact ⟨_, _, rel⟩
      obtain ⟨m₂, k₂, rel₂'⟩ := rel₂'
      obtain ⟨b1, hb1⟩ : ∃ b1, link_notice_is_unreachable x = ok b1 :=
        ⟨_, StackEffect.link_notice_is_unreachable_eq x⟩
      obtain ⟨r, run⟩ := ih l' i' _ _ m₂ k₂ (b || b1) (by have := hμ T rel₁ e; omega) rel₁' rel₂'
      exact ⟨r, .up e hb1 (deliver_of_arrive ea) run⟩
    | Taken => exact ⟨_, .stop e (fun x hx => by cases hx)⟩
    | Nothing => exact ⟨_, .stop e (fun x hx => by cases hx)⟩

/-- `drain_link_up` is a run of its loop from the stack's link, IP and
link-failure flag at the stack's time, then `sync_link_due`. -/
theorem drain_link_up_run {st st' : (Stack R MB)} (run : Stack.drain_link_up st = ok st') :
    ∃ r, StackEffect.DrainRun st.last_now st.link st.ip st.link_failed r ∧
      st' = { st with link := r.1, ip := r.2.1, link_failed := r.2.2, link_due := st'.link_due } ∧
      st'.link_due.val = min r.1.due.val r.1.arp_due.val := by
  rw [StackEffect.drain_link_up_eq] at run
  obtain ⟨⟨l, i, b⟩, hloop, run⟩ := Library.bind_ok_inv run
  obtain ⟨e, due⟩ := sync_link_due_spec run
  exact ⟨(l, i, b), (StackEffect.drain_link_up_loop_iff _ _ _ _ _).mp hloop, e, due⟩

/-- `drain_link_up` returns when its loop does. -/
theorem drain_link_up_returns {st : (Stack R MB)} {r : LinkState × (IpState R MB) × Bool}
    (run : StackEffect.DrainRun st.last_now st.link st.ip st.link_failed r) :
    ∃ st', Stack.drain_link_up st = ok st' := by
  rw [StackEffect.drain_link_up_eq, (StackEffect.drain_link_up_loop_iff _ _ _ _ _).mpr run, Std.bind_ok]
  exact sync_link_due_returns _

end StackDriven
