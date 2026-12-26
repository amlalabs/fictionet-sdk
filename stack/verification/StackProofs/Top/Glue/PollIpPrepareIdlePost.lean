import StackProofs.Top.Glue.PollIpPrepareIdleLeaves

/-! Seven-stage postcondition and fixed-point reconstruction for native
`(ipLayer R MB).prepare ip tick = ok (none, ip')`.

Threads the stage-wise leaves from `PollIpPrepareIdleLeaves` through all seven
stages of `Ip.prepare` (want wake, route clock, IPv4 ident wake, path-MTU clock,
owed ICMP settlement, reassembly expiry, and final ICMP head check), preserving
`IpIcmpRingWf` across `Host.settle_owed` so active reassembly expiry can be
discharged separately from the idle-reassembly case. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open StackDriven.Prepare (ipLayer)
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

private abbrev StackIp (R MB : Usize) := StackDriven.IpState R MB
private abbrev StackHost (R MB : Usize) :=
  Host (IpArena R MB) (Array Cidr4 4#usize) (Array Cidr6 4#usize)
    (Array routes.Route4 8#usize) (Array routes.Route6 8#usize)
    (Array reasm.Slot 4#usize) (Array U8 R)
    (Array icmp.Message 4#usize) (Array U8 MB)
    (Array PathMtu4 61#usize) (Array Pmtu6 61#usize)
private abbrev StackIcmpState (R MB : Usize) :=
  icmp.Icmp (IpArena R MB) (Array Cidr4 4#usize) (Array Cidr6 4#usize)
    (Array routes.Route4 8#usize) (Array routes.Route6 8#usize)
    (Array reasm.Slot 4#usize) (Array U8 R)
    (Array icmp.Message 4#usize) (Array U8 MB)
    (Array PathMtu4 61#usize) (Array Pmtu6 61#usize)

section StagePost

variable {R MB : Usize}

private theorem callNow_lt_u64_max' (tick : U64) : (Machines.callNow tick).val < U64.max := by
  rw [Machines.callNow_val, U64.max_eq]; omega

private theorem icmp_pop_keeps_ringWf {q q' : StackIcmpState R MB}
    (hWf : IpIcmpRingWf q) (hPop : icmp.Icmp.pop (ipMem R MB) q = ok q') :
    IpIcmpRingWf q' := by
  unfold icmp.Icmp.pop at hPop
  by_cases hZ : q.len = 0#usize
  · simp only [hZ, ↓reduceIte, ok.injEq] at hPop; subst hPop; exact hWf
  · simp only [hZ, ↓reduceIte] at hPop
    have hLenPos : 0 < q.len.val := by
      have : q.len.val ≠ 0 := fun e => hZ (UScalar.eq_of_val_eq e); omega
    obtain ⟨i, hi, hPop⟩ := Library.bind_ok_inv hPop
    obtain ⟨i1, hi1, hPop⟩ := Library.bind_ok_inv hPop
    obtain ⟨i2, hi2, hOk⟩ := Library.bind_ok_inv hPop
    cases Library.ok_inj hOk
    obtain ⟨ia, hia, hiav⟩ := Library.ok_of_spec
      (Usize.add_spec (x := q.start) (y := 1#usize)
        (by have := hWf.startLt; have := hWf.countLe; scalar_tac))
    cases Library.ok_inj (hi.symm.trans hia)
    have h1v : (1#usize).val = 1 := rfl
    have hiv : i.val = q.start.val + 1 := by rw [hiav, h1v]
    have hi1v : i1.val = (q.start.val + 1) % q.count.val := by
      by_cases hLt : i < q.count
      · simp only [hLt, ↓reduceIte, ok.injEq] at hi1; subst hi1
        have : i.val < q.count.val := hLt
        rw [Nat.mod_eq_of_lt (by omega), hiv]
      · simp only [hLt, ↓reduceIte, ok.injEq] at hi1; subst hi1
        have hGe : q.count.val ≤ i.val := Nat.le_of_not_lt hLt
        have hEq : q.start.val + 1 = q.count.val := by have := hWf.startLt; omega
        rw [hEq, Nat.mod_self]; rfl
    obtain ⟨is, his, hisv⟩ := Library.ok_of_spec
      (Usize.sub_spec (x := q.len) (y := 1#usize) (by show 1 ≤ q.len.val; omega))
    cases Library.ok_inj (hi2.symm.trans his)
    have hi2v : i2.val = q.len.val - 1 := by rw [hisv.1, h1v]
    refine ⟨hWf.countPos, ?_, ?_, hWf.countLe, hWf.bytesRoom, hWf.sizeLe, ?_⟩
    · dsimp only; rw [hi1v]; exact Nat.mod_lt _ hWf.countPos
    · dsimp only; have := hWf.lenLe; omega
    · intro k hk; dsimp only at hk ⊢
      have hMod : (i1.val + k) % q.count.val = (q.start.val + (k + 1)) % q.count.val := by
        rw [hi1v, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc, Nat.add_comm 1 k]
      rw [hMod]; exact hWf.activeLen (k + 1) (by omega)

private theorem front_fitting_loop_keeps_ringWf
    {q : StackIcmpState R MB} {entries : Slice Pmtu6} {link : U32} {now expiry : U64}
    {o : Option (layer.Header (fictionet_interface_packets.Frame U32))}
    {mq : Array icmp.Message 4#usize} {mb : Array U8 MB} {cnt sz st ln : Usize}
    (hWf : IpIcmpRingWf q)
    (hLoop : icmp.Icmp.front_fitting_loop (ipMem R MB) q entries link now expiry =
      ok (o, mq, mb, cnt, sz, st, ln)) :
    IpIcmpRingWf ({ queue := mq, bytes := mb, count := cnt, size := sz, start := st, len := ln } :
      StackIcmpState R MB) := by
  have hInd : ∀ (fuel : Nat) (q0 : StackIcmpState R MB), q0.len.val = fuel →
      IpIcmpRingWf q0 →
      icmp.Icmp.front_fitting_loop (ipMem R MB) q0 entries link now expiry =
        ok (o, mq, mb, cnt, sz, st, ln) →
      IpIcmpRingWf ({ queue := mq, bytes := mb, count := cnt, size := sz, start := st, len := ln } :
        StackIcmpState R MB) := by
    intro fuel
    induction fuel with
    | zero =>
      intro q0 hZ hW hL
      rw [icmp.Icmp.front_fitting_loop] at hL
      have hNotGt : ¬ (q0.len > 0#usize) := by intro h; have : 0 < q0.len.val := h; omega
      simp only [hNotGt, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hL
      obtain ⟨-, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hL; exact hW
    | succ n ih =>
      intro q0 hS hW hL
      rw [icmp.Icmp.front_fitting_loop] at hL
      have hGt : q0.len > 0#usize := by show 0 < q0.len.val; omega
      simp only [hGt, ↓reduceIte] at hL
      obtain ⟨_, _, hL⟩ := Library.bind_ok_inv hL
      obtain ⟨_, _, hL⟩ := Library.bind_ok_inv hL
      obtain ⟨fits, _, hL⟩ := Library.bind_ok_inv hL
      cases fits with
      | true =>
        simp only [↓reduceIte] at hL
        obtain ⟨_, _, hOk⟩ := Library.bind_ok_inv hL
        simp only [ok.injEq, Prod.mk.injEq] at hOk
        obtain ⟨-, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hOk; exact hW
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hL
        obtain ⟨q1, hPop, hRest⟩ := Library.bind_ok_inv hL
        have hLen1 : q1.len.val = n := by
          unfold icmp.Icmp.pop at hPop
          have h0v : (0#usize).val = 0 := rfl
          have hNz : q0.len ≠ 0#usize := fun e => by have := congrArg UScalar.val e; omega
          simp only [hNz, ↓reduceIte] at hPop
          obtain ⟨_, _, hPop⟩ := Library.bind_ok_inv hPop
          obtain ⟨_, _, hPop⟩ := Library.bind_ok_inv hPop
          obtain ⟨i2, hi2, hOk⟩ := Library.bind_ok_inv hPop
          cases Library.ok_inj hOk
          obtain ⟨is, his, hisv⟩ := Library.ok_of_spec
            (Usize.sub_spec (x := q0.len) (y := 1#usize) (by show 1 ≤ q0.len.val; omega))
          cases Library.ok_inj (hi2.symm.trans his)
          have h1v : (1#usize).val = 1 := rfl
          dsimp only; omega
        exact ih q1 hLen1 (icmp_pop_keeps_ringWf hW hPop) hRest
  exact hInd q.len.val q rfl hWf hLoop

private theorem host_settle_owed_keeps_ringWf {h h' : StackHost R MB} {tick : U64}
    (hWf : IpIcmpRingWf h.icmp)
    (hRun : Host.settle_owed (ipMem R MB) h tick = ok h') :
    IpIcmpRingWf h'.icmp := by
  unfold Host.settle_owed at hRun
  obtain ⟨_, _, hRun⟩ := Library.bind_ok_inv hRun
  obtain ⟨_, _, hRun⟩ := Library.bind_ok_inv hRun
  obtain ⟨_, _, hRun⟩ := Library.bind_ok_inv hRun
  simp only [lift, bind_ok] at hRun
  obtain ⟨⟨_, i3⟩, hFF, hTail⟩ := Library.bind_ok_inv hRun
  unfold icmp.Icmp.front_fitting at hFF
  obtain ⟨⟨_, mq, mb, cnt, sz, st, ln⟩, hLoop, hFFEq⟩ := Library.bind_ok_inv hFF
  cases (Prod.mk.inj (Library.ok_inj hFFEq)).2.symm
  have hWf3 := front_fitting_loop_keeps_ringWf hWf hLoop
  simp only [uncurry_apply_pair] at hTail
  by_cases hNe : (ln != h.icmp.len) = true
  · simp only [hNe, ↓reduceIte] at hTail
    obtain ⟨⟨_, s1⟩, hTick, hOk⟩ := Library.bind_ok_inv hTail
    cases Library.ok_inj hOk
    unfold Host.tick at hTick
    rw [Machines.call_time_eq, bind_ok] at hTick
    split at hTick <;> (cases (Prod.mk.inj (Library.ok_inj hTick)).2; exact hWf3)
  · simp only [hNe, Bool.false_eq_true, ↓reduceIte, ok.injEq] at hTail
    subst hTail; exact hWf3

end StagePost

end StackGlue.Poll
