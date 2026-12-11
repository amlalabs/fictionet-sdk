import StackProofs.Lemmas.Driven.DrainLinkUp
import StackProofs.Effect.Tx.PrepareLink

/-! # `prepare_link` in the driven steps

`Stack::prepare_link` (`stack/src/tx.rs:223`) asks the link's `prepare` at
the stack's time, pulls the link's notices into IP when the link owes any
(`drain_link_up`), sets the stack's link deadline, and answers the plan of
the frame the link prepared. Both `Call.link` and `Call.linkEmit` start
with it. `prepare_link_keeps` follows it one layer call at a time; the
frame the link planned is the one its `emit` writes: with no pull the link
as `prepare` left it, and after the pulls a link where it is settled
(`PullKeepsPlan`),
and the plan asks no padding (`prepare_pads_nothing`). -/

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
  {Rel₂ : IpState R MB → List E₂ → List (IpEv Q₂ A₂) → Prop}

/-- **`prepare_link` from a related link and IP.** The link and IP keep their
relations within the call, joined as before; what `Own` reads moves only as
`LinkKeeps` and `IpKeeps` allow; the stack's clock is as it was and its
link deadline the link's earliest; and a plan is of a frame the link's
`emit` writes, of the plan's length, with no padding. -/
theorem prepare_link_keeps
    (hl : Machines.Calls.MeetsRfc linkTakes linkApi r₁ rd₁ b₁ back bk₁ Rel₁ sz₁ sz₀)
    (hi : Machines.Calls.MeetsRfc (ipTakes R MB) ipApi r₂ rd₂ b₂ bk₁ (pairBack bk₂) Rel₂ sz₂ sz₁)
    (lo : LinkOwn r₁ Rel₁) (io : IpOwn r₂ Rel₂) (keep : PullKeepsPlan Rel₁)
    {st st₁ : Stack R MB} {plan : Option tx.LinkPlan} (run : tx.Stack.prepare_link st = ok (plan, st₁))
    {g₁ : List E₁} {g₂ : List E₂} {l₁ : List E₁} {l₂ : List E₂} {h₁ : List LinkH}
    {h₂ : List (IpEv Q₂ A₂)} {hp : List (TransEv Q₃ X₃ Q₄ X₄)} {h₃ : List (TcpEv Q₃ X₃)}
    {h₄ : List (UdpEv Q₄ X₄)} {H : List (DrivenEv Q₃ X₃ Q₄ X₄)}
    (o₁ : Holds Rel₁ r₁ g₁ st.last_now st.link l₁ h₁) (o₂ : Holds Rel₂ r₂ g₂ st.last_now st.ip l₂ h₂)
    (j : Joins upRouted fictionet_layer_tcp.PROTOCOL fictionet_layer_udp.PROTOCOL h₁ h₂ hp h₃ h₄ H) :
    ∃ (l₁' : List E₁) (l₂' : List E₂) (h₁' : List LinkH) (h₂' : List (IpEv Q₂ A₂)),
      Holds Rel₁ r₁ g₁ st.last_now st₁.link l₁' h₁' ∧ Holds Rel₂ r₂ g₂ st.last_now st₁.ip l₂' h₂' ∧
      Joins upRouted fictionet_layer_tcp.PROTOCOL fictionet_layer_udp.PROTOCOL h₁' h₂' hp h₃ h₄ H ∧
      LinkKeeps st.link st₁.link st.last_now ∧ IpKeeps st.ip st₁.ip st.last_now ∧
      st₁.last_now = st.last_now ∧ st₁.link_due.val = min st₁.link.due.val st₁.link.arp_due.val ∧
      ∀ p, plan = some p → ∃ hd : fictionet_core.layer.Header Device,
        p.len = hd.len ∧ p.frame_len = hd.len ∧ hd.len.val ≤ b₁ ∧
        Emits r₁ Rel₁ st₁.link l₁' h₁' hd st.last_now := by
  rw [StackEffect.Tx.prepare_link_eq] at run
  obtain ⟨⟨next, l⟩, hprep, run⟩ := Library.bind_ok_inv run
  obtain ⟨self1, h1, run⟩ := Library.bind_ok_inv run
  obtain ⟨self2, h2, run⟩ := Library.bind_ok_inv run
  obtain ⟨out, s', es, e, o₁', hsome⟩ := holds_prepare hl o₁
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (hprep.symm.trans e)
  have lk₀ := lo.holds o₁ o₁'
  -- What the link planned: the link as `prepare` left it, owing notices,
  -- or, after the first pull, settled through the pulls.
  let P : LinkState → List E₁ → List LinkH → Prop := fun s m k =>
    ∀ hd, next = some hd → linkTakes.LayerInst.prepare s st.last_now = ok (some hd, s) ∨
      (s = l ∧ m = l₁ ++ es ∧ k = h₁ ∧ 0 < l.owed_up_len.val)
  have hP : ∀ {s l h p s' es}, P s l h → Rel₁ s l h → linkTakes.pull s st.last_now = ok (p, s') →
      Rel₁ s' (l ++ es) (h ++ pulled p) → r₁.At (r₁.clock l st.last_now) es →
      P s' (l ++ es) (h ++ pulled p) := by
    intro s m k p s' es' pP rel pull _ _ hd hd'
    rcases pP hd hd' with settled | ⟨rfl, -, -, owes⟩
    · exact Or.inl (keep.pulled st.last_now rel settled pull)
    · exact Or.inl (keep.first st.last_now o₁.1 (hd' ▸ e) owes pull)
  -- The notices, then the deadline.
  have mid : ∃ (m₁ : List E₁) (m₂ : List E₂) (k₁ : List LinkH) (k₂ : List (IpEv Q₂ A₂)),
      Holds Rel₁ r₁ g₁ st.last_now self1.link m₁ k₁ ∧ Holds Rel₂ r₂ g₂ st.last_now self1.ip m₂ k₂ ∧
      Joins upRouted fictionet_layer_tcp.PROTOCOL fictionet_layer_udp.PROTOCOL k₁ k₂ hp h₃ h₄ H ∧
      (∀ hd, next = some hd →
        linkTakes.LayerInst.prepare self1.link st.last_now = ok (some hd, self1.link) ∨
          (self1.link = l ∧ m₁ = l₁ ++ es ∧ k₁ = h₁)) ∧
      LinkKeeps st.link self1.link st.last_now ∧
      IpKeeps st.ip self1.ip st.last_now ∧ self1.last_now = st.last_now := by
    split at h1
    · rename_i owes
      have p₀ : P l (l₁ ++ es) h₁ := fun hd hd' => Or.inr ⟨rfl, rfl, rfl, owes⟩
      obtain ⟨r, drun, est, -⟩ := drain_link_up_run h1
      obtain ⟨m₁, m₂, k₁, k₂, q₁, q₂, j', p', lk, ik⟩ :=
        drain_run_keeps hl hi lo io P hP drun o₁' o₂ j p₀
      have e₁ : self1.link = r.1 := by rw [est]
      have e₂ : self1.ip = r.2.1 := by rw [est]
      have e₃ : self1.last_now = st.last_now := by rw [est]
      rw [e₁, e₂]
      exact ⟨m₁, m₂, k₁, k₂, q₁, q₂, j',
        fun hd hd' => (p' hd hd').imp id fun h => ⟨h.1, h.2.1, h.2.2.1⟩, lk₀.trans lk, ik, e₃⟩
    · obtain rfl := Library.ok_inj h1
      exact ⟨_, _, _, _, o₁', o₂, j, fun hd hd' => Or.inr ⟨rfl, rfl, rfl⟩, lk₀, IpKeeps.refl _ _, rfl⟩
  obtain ⟨m₁, m₂, k₁, k₂, q₁, q₂, j', pP, lk, ik, last⟩ := mid
  obtain ⟨est₂, due⟩ := sync_link_due_spec h2
  have f₁ : self2.link = self1.link := by rw [est₂]
  have f₂ : self2.ip = self1.ip := by rw [est₂]
  have f₃ : self2.last_now = self1.last_now := by rw [est₂]
  cases next with
  | none =>
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    refine ⟨m₁, m₂, k₁, k₂, f₁ ▸ q₁, f₂ ▸ q₂, j', f₁ ▸ lk, f₂ ▸ ik, f₃.trans last, by rw [f₁]; exact due, ?_⟩
    intro p hp'
    cases hp'
  | some hd =>
    obtain ⟨len, -, emit₀, -⟩ := hsome hd rfl
    have least : hd.least.val ≤ hd.len.val := prepare_pads_nothing st.last_now o₁.1 e
    have nlt : ¬ hd.len < hd.least := by
      intro hlt
      have : hd.len.val < hd.least.val := hlt
      omega
    simp only [nlt, ↓reduceIte] at run
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    refine ⟨m₁, m₂, k₁, k₂, f₁ ▸ q₁, f₂ ▸ q₂, j', f₁ ▸ lk, f₂ ▸ ik, f₃.trans last, by rw [f₁]; exact due, ?_⟩
    intro p hp'
    obtain rfl := Option.some.inj hp'
    have emits : Emits r₁ Rel₁ self1.link m₁ k₁ hd st.last_now := by
      rcases pP hd rfl with settled | ⟨eq, em, ek⟩
      · exact emits_of_settled hl q₁.1 settled
      · rw [eq, em, ek]; exact emit₀
    exact ⟨hd, rfl, rfl, len, f₁ ▸ emits⟩

/-- **`prepare_link` returns** from a related link and IP. -/
theorem prepare_link_returns
    (hl : Machines.Calls.MeetsRfc linkTakes linkApi r₁ rd₁ b₁ back bk₁ Rel₁ sz₁ sz₀)
    (hi : Machines.Calls.MeetsRfc (ipTakes R MB) ipApi r₂ rd₂ b₂ bk₁ (pairBack bk₂) Rel₂ sz₂ sz₁)
    (ends : PullsEnd Rel₁)
    {st : Stack R MB} {l₁ : List E₁} {h₁ : List LinkH} {l₂ : List E₂} {h₂ : List (IpEv Q₂ A₂)}
    (rel₁ : Rel₁ st.link l₁ h₁) (rel₂ : Rel₂ st.ip l₂ h₂) : ∃ r, tx.Stack.prepare_link st = ok r := by
  rw [StackEffect.Tx.prepare_link_eq]
  obtain ⟨out, s', es, e, rel₁', -⟩ := hl.prepare st.last_now rel₁
  refine bind_ex e ?_
  have mid : ∃ self1, (if s'.owed_up_len > 0#usize then Stack.drain_link_up { st with link := s' }
      else ok { st with link := s' }) = ok self1 := by
    split
    · obtain ⟨r, drun⟩ := drain_returns hl hi ends st.last_now st.link_failed rel₁' rel₂
      exact drain_link_up_returns (st := { st with link := s' }) drun
    · exact ⟨_, rfl⟩
  obtain ⟨self1, h1⟩ := mid
  refine bind_ex h1 ?_
  obtain ⟨self2, h2⟩ := sync_link_due_returns self1
  refine bind_ex h2 ?_
  cases out with
  | none => exact ⟨_, rfl⟩
  | some hd =>
    by_cases hlt : hd.len < hd.least
    · exact ⟨(some { len := hd.len, frame_len := hd.least }, self2), by simp [hlt]⟩
    · exact ⟨(some { len := hd.len, frame_len := hd.len }, self2), by simp [hlt]⟩

end StackDriven
