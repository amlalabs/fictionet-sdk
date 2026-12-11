import StackProofs.Lemmas.Driven.PrepareIp
import StackProofs.Lemmas.Driven.EmitIp

/-! # The driven step `ipEmit`: `prepare_ip` planning a packet, then `emit_ip`

`net`'s `drain_ip` (`net/src/iface.rs:546-556`) writes the packet
`prepare_ip` planned into a buffer of the plan's frame length: IP's `emit`
writes the packet after the link header's room, the link's `wrap` writes
its header in front (the header `prepare_ip` was answered), and the
stack zeroes the rest of the buffer. The link's frame, padded with zeros
to its least length, is exactly what crosses the stack's lower side.
`ipEmit_returns`: on a buffer of the plan's frame length, `emit_ip`
returns. -/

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

/-- **The step `ipEmit`.** From a related state, `prepare_ip` planning a
packet and `emit_ip` on a buffer of the plan's frame length keep the
relation, each part's log grown by events at the clock it reads at the
stack's time, and exactly the octets written go down. -/
theorem ipEmit_keeps
    (hl : Machines.Calls.MeetsRfc linkTakes linkApi r₁ rd₁ b₁ back bk₁ Rel₁ sz₁ sz₀)
    (hi : Machines.Calls.MeetsRfc (ipTakes R MB) ipApi r₂ rd₂ b₂ bk₁ (pairBack bk₂) Rel₂ sz₂ sz₁)
    (lo : LinkOwn r₁ Rel₁) (io : IpOwn r₂ Rel₂)
    {s : State R MB M Bf Rn Rw Ow UX UM UP UR UAD} {g : List (Part E₁ E₂ E₃ E₄)}
    {H : List (DrivenEv Q₃ X₃ Q₄ X₄)} (hrel : Rel Rel₁ Rel₂ Rel₃ Rel₄ s g H)
    {st₁ st' : (Stack R MB)} {plan : tx.IpOnlyPlan} {out out' : Slice U8}
    (prep : tx.Stack.prepare_ip s.stack = ok (some (.Emit plan), st₁))
    (hlen : out.length = plan.frame_len.val) (run : tx.Stack.emit_ip st₁ plan out = ok (st', out')) :
    ∃ H', StackWithin r₁ r₂ r₃ r₄ (Rel Rel₁ Rel₂ Rel₃ Rel₄) g s.stack.last_now
      { s with stack := st' } H' ∧ Crossed (.wrote out') H H' := by
  obtain ⟨h₁, h₂, hp, h₃, h₄, o₁, o₂, o₃, o₄, j, own⟩ := rel_holds (r₁ := r₁) (r₂ := r₂)
    (r₃ := r₃) (r₄ := r₄) hrel s.stack.last_now
  obtain ⟨r, prun, hstep, est, -⟩ := prepare_ip_parts prep
  obtain ⟨l₁', l₂', h₁', h₂', q₁, q₂, j', lk, ik, emits⟩ :=
    prepare_ip_run_keeps hl hi lo io prun rfl o₁ o₂ j
  obtain ⟨u, hd, total, rfl, add, header, szd, em⟩ := emits plan hstep
  have f₁ : st₁.link = r.1 := by rw [est]
  have f₂ : st₁.ip = r.2.1 := by rw [est]
  have f₃ : st₁.last_now = s.stack.last_now := by rw [est]
  rw [← f₁] at q₁ lk header
  rw [← f₂] at q₂ ik em
  have totalv : total.val = hd.len.val + u.len.val := Library.add_val add
  have hfl : (StackEffect.Tx.ipPlan hd u total).frame_len.val =
      if total.val < hd.least.val then hd.least.val else total.val := by
    by_cases hlt : total < hd.least
    · have : total.val < hd.least.val := hlt
      simp [StackEffect.Tx.ipPlan, hlt, this]
    · have : ¬ total.val < hd.least.val := hlt
      simp [StackEffect.Tx.ipPlan, hlt, this]
  have frameFits : total.val ≤ (StackEffect.Tx.ipPlan hd u total).frame_len.val := by
    rw [hfl]
    split <;> omega
  obtain ⟨next, written, body, packet, pre, frame, erun, nextEq, nextDue, bodyLen, ipE, preLen,
      prePacket, wrapE, frameLen, writtenVal⟩ :=
    emit_ip_assemble st₁ (StackEffect.Tx.ipPlan hd u total) out
      (by show hd.len.val ≤ total.val; omega) frameFits hlen
      (fun body hbody => by
        rw [f₃]
        obtain ⟨s'', o'', es, e, olen, -⟩ := em body (by
          rw [hbody]
          show total.val - hd.len.val = u.len.val
          omega)
        exact ⟨s'', o'', e, by rw [olen, hbody]; show u.len.val = total.val - hd.len.val; omega⟩)
      (fun pre hpre => by
        rw [f₃]
        obtain ⟨s'', o'', es, e, olen, odrop, -⟩ := holds_wrap hl q₁ header pre
          (by rw [hpre]; show hd.len.val ≤ total.val; omega)
          (by
            have : pre.length - hd.len.val = u.len.val := by
              rw [hpre]
              show total.val - hd.len.val = u.len.val
              omega
            rw [this]
            exact szd)
        exact ⟨s'', o'', e, olen, odrop⟩)
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (run.symm.trans erun)
  rw [f₃] at ipE wrapE
  -- IP wrote the packet.
  obtain ⟨s₂, o₂', es₂, e₂, -, q₂'⟩ := holds_emit q₂ em body (by
    rw [bodyLen]
    show total.val - hd.len.val = u.len.val
    omega)
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ipE.symm.trans e₂)
  -- The link wrapped it.
  obtain ⟨s₁, o₁', es₁, e₁, -, -, q₁'⟩ := holds_wrap hl q₁ header pre
    (by rw [preLen]; show hd.len.val ≤ total.val; omega)
    (by
      have : pre.length - hd.len.val = u.len.val := by
        rw [preLen]
        show total.val - hd.len.val = u.len.val
        omega
      rw [this]
      exact szd)
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (wrapE.symm.trans e₁)
  have hdrop : pre.val.drop hd.len.val = packet.val := prePacket
  rw [hdrop] at q₁'
  have j'' : Joins upRouted fictionet_layer_tcp.PROTOCOL fictionet_layer_udp.PROTOCOL
      (h₁' ++ [.above (.unit u.requested packet.val),
        .down (.unit hd.requested (pad hd.least.val frame.val))])
      (h₂' ++ [.down (.unit u.requested packet.val)]) hp h₃ h₄
      (H ++ [.down (.unit hd.requested (pad hd.least.val frame.val))]) := by
    simpa [Item.asked] using
      (j'.ipDown (.unit u.requested packet.val)).linkDown (.unit hd.requested (pad hd.least.val frame.val))
  refine ⟨_, within_of_holds (by rw [nextEq]; exact q₁')
    (by rw [nextEq]; exact q₂') o₃ o₄ j'' ?_, ?_⟩
  · refine own_of_keeps own (lk.trans (lo.holds q₁ q₁'))
      (ik.trans (io.holds q₂ q₂')) ?_ rfl nextDue
    rw [nextEq]
    exact f₃
  · refine ⟨by simp, hd.requested, ?_⟩
    have flen : frame.val.length = total.val := by
      simpa only [Slice.length, StackEffect.Tx.ipPlan] using frameLen
    have wv : out'.val = pad hd.least.val frame.val := by
      rw [writtenVal, pad, flen, hfl]
      have : (StackEffect.Tx.ipPlan hd u total).total = total := rfl
      rw [this]
      congr 2
      split <;> omega
    rw [wv]
    simp

/-- **`emit_ip` returns** on the plan `prepare_ip` gave from a related
state and a buffer of the plan's frame length: IP's `emit` writes the
packet (`EmitsAt`) and the link's `wrap` its header (the link's `header`
answered `Now`), so `emit_ip_assemble` runs to its end. -/
theorem ipEmit_returns
    (hl : Machines.Calls.MeetsRfc linkTakes linkApi r₁ rd₁ b₁ back bk₁ Rel₁ sz₁ sz₀)
    (hi : Machines.Calls.MeetsRfc (ipTakes R MB) ipApi r₂ rd₂ b₂ bk₁ (pairBack bk₂) Rel₂ sz₂ sz₁)
    (lo : LinkOwn r₁ Rel₁) (io : IpOwn r₂ Rel₂)
    {s : State R MB M Bf Rn Rw Ow UX UM UP UR UAD} {g : List (Part E₁ E₂ E₃ E₄)}
    {H : List (DrivenEv Q₃ X₃ Q₄ X₄)} (hrel : Rel Rel₁ Rel₂ Rel₃ Rel₄ s g H)
    {st₁ : (Stack R MB)} {plan : tx.IpOnlyPlan}
    (prep : tx.Stack.prepare_ip s.stack = ok (some (.Emit plan), st₁)) (out : Slice U8)
    (hlen : out.length = plan.frame_len.val) :
    ∃ r, tx.Stack.emit_ip st₁ plan out = ok r := by
  obtain ⟨h₁, h₂, hp, h₃, h₄, rel₁, rel₂, -, -, j, -⟩ := hrel
  have o₁ : Holds Rel₁ r₁ (bottoms g) s.stack.last_now s.stack.link (bottoms g) h₁ := Holds.start rel₁
  have o₂ : Holds Rel₂ r₂ (middles g) s.stack.last_now s.stack.ip (middles g) h₂ := Holds.start rel₂
  obtain ⟨r, prun, hstep, est, -⟩ := prepare_ip_parts prep
  obtain ⟨l₁', l₂', h₁', h₂', q₁, q₂, j', lk, ik, emits⟩ :=
    prepare_ip_run_keeps hl hi lo io prun rfl o₁ o₂ j
  obtain ⟨u, hd, total, rfl, add, header, szd, em⟩ := emits plan hstep
  have f₁ : st₁.link = r.1 := by rw [est]
  have f₂ : st₁.ip = r.2.1 := by rw [est]
  have f₃ : st₁.last_now = s.stack.last_now := by rw [est]
  rw [← f₁] at q₁ lk header
  rw [← f₂] at q₂ ik em
  have totalv : total.val = hd.len.val + u.len.val := Library.add_val add
  have hfl : (StackEffect.Tx.ipPlan hd u total).frame_len.val =
      if total.val < hd.least.val then hd.least.val else total.val := by
    by_cases hlt : total < hd.least
    · have : total.val < hd.least.val := hlt
      simp [StackEffect.Tx.ipPlan, hlt, this]
    · have : ¬ total.val < hd.least.val := hlt
      simp [StackEffect.Tx.ipPlan, hlt, this]
  have frameFits : total.val ≤ (StackEffect.Tx.ipPlan hd u total).frame_len.val := by
    rw [hfl]
    split <;> omega
  obtain ⟨next, written, body, packet, pre, frame, erun, nextEq, nextDue, bodyLen, ipE, preLen,
      prePacket, wrapE, frameLen, writtenVal⟩ :=
    emit_ip_assemble st₁ (StackEffect.Tx.ipPlan hd u total) out
      (by show hd.len.val ≤ total.val; omega) frameFits hlen
      (fun body hbody => by
        rw [f₃]
        obtain ⟨s'', o'', es, e, olen, -⟩ := em body (by
          rw [hbody]
          show total.val - hd.len.val = u.len.val
          omega)
        exact ⟨s'', o'', e, by rw [olen, hbody]; show u.len.val = total.val - hd.len.val; omega⟩)
      (fun pre hpre => by
        rw [f₃]
        obtain ⟨s'', o'', es, e, olen, odrop, -⟩ := holds_wrap hl q₁ header pre
          (by rw [hpre]; show hd.len.val ≤ total.val; omega)
          (by
            have : pre.length - hd.len.val = u.len.val := by
              rw [hpre]
              show total.val - hd.len.val = u.len.val
              omega
            rw [this]
            exact szd)
        exact ⟨s'', o'', e, olen, odrop⟩)
  exact ⟨_, erun⟩

end StackDriven
