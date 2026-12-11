import StackProofs.Lemmas.Driven.Bridges
import StackProofs.Lemmas.Driven.Vars
import StackProofs.Lemmas.Driven.Down
import StackProofs.Lemmas.Driven.Up
import StackProofs.Lemmas.Driven.LinkDue
import StackProofs.Effect.Tx.PrepareIpLoop
import StackProofs.Effect.Tx.PrepareIp

/-! # `prepare_ip` in the driven steps

`Stack::prepare_ip` (`stack/src/tx.rs:258`) asks IP's `prepare` at the
stack's time and the link's `header` for IP's unit: `Now` plans the frame,
`Later` asks the link to resolve the next hop (`want`), and `Never` drops
the unit (IP's `unsent`, RFC 1122 3.4) and asks IP again. Both `Call.ip`
and `Call.ipEmit` start with it.

* `prepare_ip_run_keeps`: along a run of its loop the link and IP keep
  their relations within the call, each item crossing between them joined;
  a planned unit is one IP's `emit` writes, under the link's `Now` header.
* `prepare_ip_run_returns`: from related link and IP the loop ends (IP's
  `burst`, `MeetsRfc.progress`, falls with each unit dropped) and the
  header and unit lengths add up in a `usize` (`b₁ + b₂ ≤ usize::MAX`).
* `prepare_ip_parts`: `prepare_ip` is its loop, then `sync_link_due`. -/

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

/-- **The link and IP along a run of `prepare_ip`'s loop.** -/
theorem prepare_ip_run_keeps
    (hl : Machines.Calls.MeetsRfc linkTakes linkApi r₁ rd₁ b₁ back bk₁ Rel₁ sz₁ sz₀)
    (hi : Machines.Calls.MeetsRfc (ipTakes R MB) ipApi r₂ rd₂ b₂ bk₁ (pairBack bk₂) Rel₂ sz₂ sz₁)
    (lo : LinkOwn r₁ Rel₁) (io : IpOwn r₂ Rel₂) {T : U64} {l : LinkState} {i : (IpState R MB)}
    {res : Option tx.IpStep} {r : LinkState × (IpState R MB) × Option tx.IpStep}
    (run : StackEffect.Tx.PrepareIpRun T l i res r) (hres : res = none) :
    ∀ {g₁ : List E₁} {g₂ : List E₂} {l₁ : List E₁} {l₂ : List E₂} {h₁ : List LinkH}
      {h₂ : List (IpEv Q₂ A₂)} {hp : List (TransEv Q₃ X₃ Q₄ X₄)} {h₃ : List (TcpEv Q₃ X₃)}
      {h₄ : List (UdpEv Q₄ X₄)} {H : List (DrivenEv Q₃ X₃ Q₄ X₄)},
      Holds Rel₁ r₁ g₁ T l l₁ h₁ → Holds Rel₂ r₂ g₂ T i l₂ h₂ →
      Joins upRouted fictionet_layer_tcp.PROTOCOL fictionet_layer_udp.PROTOCOL h₁ h₂ hp h₃ h₄ H →
      ∃ (l₁' : List E₁) (l₂' : List E₂) (h₁' : List LinkH) (h₂' : List (IpEv Q₂ A₂)),
        Holds Rel₁ r₁ g₁ T r.1 l₁' h₁' ∧ Holds Rel₂ r₂ g₂ T r.2.1 l₂' h₂' ∧
        Joins upRouted fictionet_layer_tcp.PROTOCOL fictionet_layer_udp.PROTOCOL h₁' h₂' hp h₃ h₄ H ∧
        LinkKeeps l r.1 T ∧ IpKeeps i r.2.1 T ∧
        ∀ plan, r.2.2 = some (.Emit plan) →
          ∃ (u : fictionet_core.layer.Header LinkReq) (hd : fictionet_core.layer.Header Device)
            (total : Usize), plan = StackEffect.Tx.ipPlan hd u total ∧ hd.len + u.len = ok total ∧
            linkTakes.LayerInst.header r.1 u.requested = ok (.Now hd) ∧ sz₁ u.requested u.len.val ∧
            EmitsAt (ipTakes R MB) r₂ Rel₂ r.2.1 l₂' h₂' u T := by
  induction run with
  | @quiet i i₁ res prepare =>
    intro g₁ g₂ m₁ m₂ h₁ h₂ hp h₃ h₄ H o₁ o₂ j
    obtain ⟨out, s', es, e, o₂', -⟩ := holds_prepare hi o₂
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (prepare.symm.trans e)
    refine ⟨_, _, _, _, o₁, o₂', j, LinkKeeps.refl _ _, io.holds o₂ o₂', ?_⟩
    intro plan hplan
    rw [hres] at hplan
    cases hplan
  | @emit i i₁ res u hd total prepare header add =>
    intro g₁ g₂ m₁ m₂ h₁ h₂ hp h₃ h₄ H o₁ o₂ j
    obtain ⟨out, s', es, e, o₂', hsome⟩ := holds_prepare hi o₂
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (prepare.symm.trans e)
    obtain ⟨-, szd, em, -⟩ := hsome u rfl
    refine ⟨_, _, _, _, o₁, o₂', j, LinkKeeps.refl _ _, io.holds o₂ o₂', ?_⟩
    intro plan hplan
    obtain rfl := tx.IpStep.Emit.inj (Option.some.inj hplan)
    exact ⟨u, hd, total, rfl, add, header, szd, em⟩
  | @later l₁ i i₁ res u prepare header want =>
    intro g₁ g₂ m₁ m₂ h₁ h₂ hp h₃ h₄ H o₁ o₂ j
    obtain ⟨out, s', es, e, o₂', -⟩ := holds_prepare hi o₂
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (prepare.symm.trans e)
    obtain ⟨s'', es', ew, o₁'⟩ := holds_want hl o₁ u.requested
    obtain rfl := Library.ok_inj (want.symm.trans ew)
    refine ⟨_, _, _, _, o₁', o₂', j, lo.holds o₁ o₁', io.holds o₂ o₂', ?_⟩
    intro plan hplan
    cases Option.some.inj hplan
  | @never i i₁ i₂ res u why r prepare header unsent rest ih =>
    intro g₁ g₂ m₁ m₂ h₁ h₂ hp h₃ h₄ H o₁ o₂ j
    obtain ⟨out, s', es, e, o₂', hsome⟩ := holds_prepare hi o₂
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (prepare.symm.trans e)
    obtain ⟨-, -, -, drop⟩ := hsome u rfl
    obtain ⟨s'', es', eu, o₂''⟩ := drop why
    obtain rfl := Library.ok_inj (unsent.symm.trans eu)
    obtain ⟨es₁, o₁'⟩ := holds_never hl o₁ header
    have j' : Joins upRouted fictionet_layer_tcp.PROTOCOL fictionet_layer_udp.PROTOCOL
        (h₁ ++ [.above (.request u.requested), .up (.never why)])
        (h₂ ++ [.down (.request u.requested), .unsent why]) hp h₃ h₄ H := by
      simpa [Item.asked] using (j.ipDown (.request u.requested)).linkNever why
    obtain ⟨n₁, n₂, k₁, k₂, q₁, q₂, j'', lk, ik, emit⟩ := ih hres o₁' o₂'' j'
    exact ⟨n₁, n₂, k₁, k₂, q₁, q₂, j'', lk, ((io.holds o₂ o₂').trans
      (io.holds o₂' o₂'')).trans ik, emit⟩

/-- **`prepare_ip`'s loop returns** from related link and IP when a link
header and an IP unit always fit a `usize` together. -/
theorem prepare_ip_run_returns
    (hl : Machines.Calls.MeetsRfc linkTakes linkApi r₁ rd₁ b₁ back bk₁ Rel₁ sz₁ sz₀)
    (hi : Machines.Calls.MeetsRfc (ipTakes R MB) ipApi r₂ rd₂ b₂ bk₁ (pairBack bk₂) Rel₂ sz₂ sz₁)
    (fits : b₁ + b₂ ≤ Usize.max) (T : U64) {l : LinkState} {l₁ : List E₁} {h₁ : List LinkH}
    (rel₁ : Rel₁ l l₁ h₁) :
    ∀ {i : (IpState R MB)} {l₂ : List E₂} {h₂ : List (IpEv Q₂ A₂)} (res : Option tx.IpStep),
      Rel₂ i l₂ h₂ → ∃ r, StackEffect.Tx.PrepareIpRun T l i res r := by
  obtain ⟨_, burst, -, -, -, -, -, falls⟩ := hi.progress
  intro i l₂ h₂ res rel₂
  suffices key : ∀ (n : Nat) (i : (IpState R MB)) (l₂ : List E₂) (h₂ : List (IpEv Q₂ A₂)),
      burst i < n → Rel₂ i l₂ h₂ → ∃ r, StackEffect.Tx.PrepareIpRun T l i res r from
    key _ i l₂ h₂ (Nat.lt_succ_self _) rel₂
  intro n
  induction n with
  | zero => intro i l₂ h₂ hlt; omega
  | succ n ih =>
    intro i l₂ h₂ hlt rel₂
    obtain ⟨out, i₁, es, e, rel₂', -, hsome, -⟩ := hi.prepare T rel₂
    cases out with
    | none => exact ⟨_, .quiet e⟩
    | some u =>
      obtain ⟨ulen, -, -, -, drop, -⟩ := hsome u rfl
      obtain ⟨x, ex, hnow, -, hnever⟩ := hl.header u.requested rel₁
      cases x with
      | Now hd =>
        obtain ⟨hlen, -, -⟩ := hnow hd rfl
        obtain ⟨total, add, -⟩ := Library.usize_add_ok hd.len u.len (by omega)
        exact ⟨_, .emit e ex add⟩
      | Later =>
        obtain ⟨l', -, ew, -⟩ := hl.want T u.requested rel₁
        exact ⟨_, .later e ex ew⟩
      | Never why =>
        obtain ⟨i₂, es', eu, rel₂'', -⟩ := drop why
        have : burst i₂ < burst i := falls T u i₁ why i₂ rel₂ e eu
        obtain ⟨r, run⟩ := ih i₂ _ _ (by omega) rel₂''
        exact ⟨r, .never e ex eu run⟩

/-- `prepare_ip` is a run of its loop from the stack's link and IP at the
stack's time, then `sync_link_due`. -/
theorem prepare_ip_parts {st st₁ : Stack R MB} {step : Option tx.IpStep}
    (run : tx.Stack.prepare_ip st = ok (step, st₁)) :
    ∃ r, StackEffect.Tx.PrepareIpRun st.last_now st.link st.ip none r ∧ r.2.2 = step ∧
      st₁ = { st with link := r.1, ip := r.2.1, link_due := st₁.link_due } ∧
      st₁.link_due.val = min r.1.due.val r.1.arp_due.val := by
  rw [StackEffect.Tx.prepare_ip_eq] at run
  obtain ⟨⟨l, i, res⟩, hloop, run⟩ := Library.bind_ok_inv run
  obtain ⟨self1, hsync, run⟩ := Library.bind_ok_inv run
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
  obtain ⟨e, due⟩ := sync_link_due_spec hsync
  exact ⟨(l, i, res), (StackEffect.Tx.prepare_ip_loop_iff _ _ _ _ _).mp hloop, rfl, e, due⟩

/-- `prepare_ip` returns when its loop does. -/
theorem prepare_ip_returns {st : Stack R MB} {r : LinkState × (IpState R MB) × Option tx.IpStep}
    (run : StackEffect.Tx.PrepareIpRun st.last_now st.link st.ip none r) :
    ∃ x, tx.Stack.prepare_ip st = ok x := by
  rcases r with ⟨l, i, res⟩
  rw [StackEffect.Tx.prepare_ip_eq, (StackEffect.Tx.prepare_ip_loop_iff _ _ _ _ _).mpr run]
  obtain ⟨self1, h⟩ := sync_link_due_returns { st with link := l, ip := i }
  exact ⟨(res, self1), by simp [h]⟩

end StackDriven
