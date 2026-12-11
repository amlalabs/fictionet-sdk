import StackProofs.Lemmas.Driven.PrepareLink
import StackProofs.Lemmas.Driven.Down
import StackProofs.Lemmas.Driven.Slices
import StackProofs.Effect.Tx.EmitLink

/-! # The driven step `linkEmit`: `prepare_link`, then `emit_link`

`net`'s `drain_link` (`net/src/iface.rs:531-535`) writes the frame
`prepare_link` planned into a buffer of the plan's length. The link's
`emit` writes it (the plan asks no padding, so the buffer is the frame),
after the pulls `prepare_link` made between the link's `prepare` and this
`emit` (`PullKeepsPlan`). Exactly the octets written cross the stack's
lower side. `linkEmit_returns`: on a buffer of the plan's length,
`emit_link` returns. -/

open Aeneas Aeneas.Std Result
open fictionet_stack
open Machines Machines.Calls

set_option autoImplicit false

namespace StackDriven

variable {R MB : Usize}

variable {M Bf Rn Rw Ow UX UM UP UR UAD : Type}
variable {E₁ E₂ E₃ E₄ Q₂ A₂ Q₃ X₃ Q₄ X₄ : Type}
variable {B₁ U₁ W₁ D₁ B₂ U₂ W₂ D₂ B₃ U₃ W₃ D₃ B₄ U₄ W₄ D₄ : Type}
variable {r₁ : Rfc E₁ B₁ U₁ W₁ D₁} {r₂ : Rfc E₂ B₂ U₂ W₂ D₂} {r₃ : Rfc E₃ B₃ U₃ W₃ D₃}
  {r₄ : Rfc E₄ B₄ U₄ W₄ D₄}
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
variable {Rel₁ : LinkState → List E₁ → List LinkH → Prop}
  {Rel₂ : (IpState R MB) → List E₂ → List (IpEv Q₂ A₂) → Prop}
  {Rel₃ : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow → List E₃ → List (TcpEv Q₃ X₃) → Prop}
  {Rel₄ : fictionet_layer_udp.Udp UX UM UP UR UAD → List E₄ → List (UdpEv Q₄ X₄) → Prop}

/-- **The step `linkEmit`.** From a related state, `prepare_link` planning a
frame and `emit_link` on a buffer of the plan's length keep the relation,
each part's log grown by events at the clock it reads at the stack's time,
and exactly the octets written go down. -/
theorem linkEmit_keeps
    (hl : Machines.Calls.MeetsRfc linkTakes linkApi r₁ rd₁ b₁ back bk₁ Rel₁ sz₁ sz₀)
    (hi : Machines.Calls.MeetsRfc (ipTakes R MB) ipApi r₂ rd₂ b₂ bk₁ (pairBack bk₂) Rel₂ sz₂ sz₁)
    (lo : LinkOwn r₁ Rel₁) (io : IpOwn r₂ Rel₂) (keep : PullKeepsPlan Rel₁)
    {s : State R MB M Bf Rn Rw Ow UX UM UP UR UAD} {g : List (Part E₁ E₂ E₃ E₄)}
    {H : List (DrivenEv Q₃ X₃ Q₄ X₄)} (hrel : Rel Rel₁ Rel₂ Rel₃ Rel₄ s g H)
    {st₁ st' : (Stack R MB)} {plan : tx.LinkPlan} {out out' : Slice U8}
    (prep : tx.Stack.prepare_link s.stack = ok (some plan, st₁)) (hlen : out.length = plan.frame_len.val)
    (run : tx.Stack.emit_link st₁ plan out = ok (st', out')) :
    ∃ H', StackWithin r₁ r₂ r₃ r₄ (Rel Rel₁ Rel₂ Rel₃ Rel₄) g s.stack.last_now
      { s with stack := st' } H' ∧ Crossed (.wrote out') H H' := by
  obtain ⟨h₁, h₂, hp, h₃, h₄, o₁, o₂, o₃, o₄, j, own⟩ := rel_holds (r₁ := r₁) (r₂ := r₂)
    (r₃ := r₃) (r₄ := r₄) hrel s.stack.last_now
  obtain ⟨l₁', l₂', h₁', h₂', q₁, q₂, j', lk, ik, last, -, emits⟩ :=
    prepare_link_keeps hl hi lo io keep prep o₁ o₂ j
  obtain ⟨hd, elen, eframe, -, em⟩ := emits plan rfl
  have hn : plan.len.val = out.length := by rw [hlen, elen, eframe]
  have hguard : (decide (plan.len ≤ plan.frame_len) && decide (plan.frame_len ≤ out.len)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rw [elen, eframe]
    · scalar_tac
  rw [StackEffect.Tx.emit_link_eq] at run
  dsimp only at run
  simp only [hguard, ↓reduceIte] at run
  obtain ⟨⟨sl, backs⟩, hidx, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨l, s1⟩, hemit, run⟩ := Library.bind_ok_inv run
  obtain ⟨out1, hout1, run⟩ := Library.bind_ok_inv run
  obtain ⟨self1, hsync, run⟩ := Library.bind_ok_inv run
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
  obtain ⟨hsl, hback⟩ := index_mut_upto_all hn hidx
  subst hsl
  rw [last] at hemit
  have hlen' : sl.length = hd.len.val := by rw [← hn, elen]
  obtain ⟨s'', o'', es, e, olen, q₁'⟩ := holds_emit q₁ em sl hlen'
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (hemit.symm.trans e)
  have nlt : ¬ plan.len < plan.frame_len := by
    intro hlt
    have : plan.len.val < plan.frame_len.val := hlt
    rw [elen, eframe] at this
    omega
  simp only [nlt, ↓reduceIte] at hout1
  obtain rfl := Library.ok_inj hout1
  have wrote : backs s1 = s1 := hback s1 (by rw [olen, ← hlen'])
  obtain ⟨est, due⟩ := sync_link_due_spec hsync
  have f₁ : self1.link = l := by rw [est]
  have f₂ : self1.ip = st₁.ip := by rw [est]
  have f₃ : self1.last_now = st₁.last_now := by rw [est]
  have lk' := lo.holds q₁ q₁'
  refine ⟨H ++ [.down (.unit hd.requested s1.val)],
    within_of_holds (by rw [f₁]; exact q₁') (by rw [f₂]; exact q₂) o₃ o₄
      (j'.linkDown (.unit hd.requested s1.val)) ?_, ?_⟩
  · refine own_of_keeps (s' := { s with stack := self1 }) own ?_ ?_ (f₃.trans last) rfl ?_
    · rw [f₁]
      exact lk.trans lk'
    · rw [f₂]
      exact ik
    · rw [f₁]
      exact due
  · refine ⟨by simp, hd.requested, ?_⟩
    rw [wrote]
    simp

/-- **`emit_link` returns** on the plan `prepare_link` gave from a related
state and a buffer of the plan's length: the plan's guard holds, the link's
`emit` writes the frame (`Emits`), and the plan asks no zero tail. -/
theorem linkEmit_returns
    (hl : Machines.Calls.MeetsRfc linkTakes linkApi r₁ rd₁ b₁ back bk₁ Rel₁ sz₁ sz₀)
    (hi : Machines.Calls.MeetsRfc (ipTakes R MB) ipApi r₂ rd₂ b₂ bk₁ (pairBack bk₂) Rel₂ sz₂ sz₁)
    (lo : LinkOwn r₁ Rel₁) (io : IpOwn r₂ Rel₂) (keep : PullKeepsPlan Rel₁)
    {s : State R MB M Bf Rn Rw Ow UX UM UP UR UAD} {g : List (Part E₁ E₂ E₃ E₄)}
    {H : List (DrivenEv Q₃ X₃ Q₄ X₄)} (hrel : Rel Rel₁ Rel₂ Rel₃ Rel₄ s g H)
    {st₁ : (Stack R MB)} {plan : tx.LinkPlan}
    (prep : tx.Stack.prepare_link s.stack = ok (some plan, st₁)) (out : Slice U8)
    (hlen : out.length = plan.frame_len.val) :
    ∃ r, tx.Stack.emit_link st₁ plan out = ok r := by
  obtain ⟨h₁, h₂, hp, h₃, h₄, rel₁, rel₂, -, -, j, -⟩ := hrel
  have o₁ : Holds Rel₁ r₁ (bottoms g) s.stack.last_now s.stack.link (bottoms g) h₁ := Holds.start rel₁
  have o₂ : Holds Rel₂ r₂ (middles g) s.stack.last_now s.stack.ip (middles g) h₂ := Holds.start rel₂
  obtain ⟨l₁', l₂', h₁', h₂', -, -, -, -, -, last, -, emits⟩ :=
    prepare_link_keeps hl hi lo io keep prep o₁ o₂ j
  obtain ⟨hd, elen, eframe, -, em⟩ := emits plan rfl
  have hn : plan.len.val = out.length := by rw [hlen, elen, eframe]
  have hguard : (decide (plan.len ≤ plan.frame_len) && decide (plan.frame_len ≤ out.len)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rw [elen, eframe]
    · scalar_tac
  have nlt : ¬ plan.len < plan.frame_len := by
    intro hlt
    have : plan.len.val < plan.frame_len.val := hlt
    rw [elen, eframe] at this
    omega
  rw [StackEffect.Tx.emit_link_eq]
  dsimp only
  simp only [hguard, ↓reduceIte]
  obtain ⟨backs, hidx⟩ := index_mut_upto_all_ok hn
  refine bind_ex hidx ?_
  obtain ⟨s'', o'', -, e, -, -⟩ := em out (by rw [← hn, elen])
  rw [← last] at e
  refine bind_ex e ?_
  simp only [nlt, ↓reduceIte, Std.bind_ok]
  obtain ⟨self1, hsync⟩ := sync_link_due_returns { st₁ with link := s'' }
  exact bind_ex hsync ⟨_, rfl⟩

end StackDriven
