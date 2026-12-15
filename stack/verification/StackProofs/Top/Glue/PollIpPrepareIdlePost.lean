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

/-- Reconstruct `(ipLayer R MB).prepare ip tick = ok (none, ip)` from
stage-wise fixed-point conditions, allowing Stage 6 to be either skipped
(`earliest = U64.MAX` or `earliest > eff`) or an explicit `Ip.expire` fixed point. -/
theorem ip_prepare_fixed_of_stages
    {ip : StackIp R MB} {tick : U64}
    (wantFuture : ip.host.want_wake = core.num.U64.MAX ∨
      (Machines.callNow tick < ip.host.want_wake ∧ ip.host.now < ip.host.want_wake))
    (routeClock : (ip.host.routes4_len ||| ip.host.routes6_len) ≠ 0#usize →
      Host.set_now (ipMem R MB) ip.host (Machines.callNow tick) = ok ip.host)
    (identFuture : ip.host.ident4_wake = 0#u64 ∨
      (Machines.callNow tick < ip.host.ident4_wake ∧ ip.host.now < ip.host.ident4_wake))
    (pathClock : Host.path_mtu_clock (ipMem R MB) ip.host (Machines.callNow tick) = ok ip.host)
    (owedSettled : ip.host.icmp.len ≠ 0#usize →
      Host.settle_owed (ipMem R MB) ip.host (Machines.callNow tick) = ok ip.host)
    (reasmFixed :
      (ip.reasm.earliest = core.num.U64.MAX ∨
        (Machines.callNow tick < ip.reasm.earliest ∧ ip.host.now < ip.reasm.earliest)) ∨
      Ip.expire (ipMem R MB) ip (core.cmp.impls.OrdU64.max (Machines.callNow tick) ip.host.now) = ok ip)
    (head : IpPrepareQuietHead ip (core.cmp.impls.OrdU64.max (Machines.callNow tick) ip.host.now)) :
    (ipLayer R MB).prepare ip tick = ok (none, ip) := by
  rcases reasmFixed with hFuture | hExpFix
  · exact IpPrepareQuietAt.prepare_none
      ⟨wantFuture, routeClock, identFuture, pathClock, owedSettled, hFuture, head⟩
  · let now := Machines.callNow tick
    have hWant :
        (if ip.host.want_wake != core.num.U64.MAX then do
          let eff ← if now > ip.host.now then ok now else ok ip.host.now
          if ip.host.want_wake = 0#u64 then
            let limit ← core.num.U64.MAX - 1#u64
            if eff < limit then eff + 1#u64 else ok limit
          else if ip.host.want_wake ≤ eff then ok core.num.U64.MAX else ok ip.host.want_wake
        else ok ip.host.want_wake) = ok ip.host.want_wake := by
      rcases wantFuture with hMax | ⟨hAfterTick, hAfterHost⟩
      · simp [hMax]
      · by_cases hMax : ip.host.want_wake = core.num.U64.MAX
        · simp [hMax]
        · have hNz : ip.host.want_wake ≠ 0#u64 := by
            intro hZ; have : now.val < ip.host.want_wake.val := hAfterTick
            rw [hZ] at this; simp at this
          have hNeMax : (ip.host.want_wake != core.num.U64.MAX) = true := by simp [hMax]
          have hAT : now < ip.host.want_wake := hAfterTick
          by_cases hLat : ip.host.now < now
          · simp only [hNeMax, hLat, ↓reduceIte, bind_ok, hNz, not_le_of_gt hAT]
          · simp only [hNeMax, hLat, ↓reduceIte, bind_ok, hNz, not_le_of_gt hAfterHost]
    have hRoutes :
        (if (ip.host.routes4_len ||| ip.host.routes6_len) != 0#usize then
          Host.set_now (ipMem R MB) ip.host now else ok ip.host) = ok ip.host := by
      by_cases hE : (ip.host.routes4_len ||| ip.host.routes6_len) = 0#usize
      · simp [hE]
      · simpa [hE] using routeClock hE
    have hOwed :
        (if ip.host.icmp.len != 0#usize then Host.settle_owed (ipMem R MB) ip.host now
          else ok ip.host) = ok ip.host := by
      by_cases hE : ip.host.icmp.len = 0#usize
      · simp [hE]
      · simpa [hE] using owedSettled hE
    have hReasm :
        (if ip.reasm.earliest != core.num.U64.MAX then do
          let eff ← if now > ip.host.now then ok now else ok ip.host.now
          let wake ← reasm.Reassembly.wake (ipMem R MB) ip.reasm
          if wake ≤ eff then Ip.expire (ipMem R MB) ip eff else ok ip
        else ok ip) = ok ip := by
      by_cases hMax : ip.reasm.earliest = core.num.U64.MAX
      · simp [hMax]
      · have hNeMax : (ip.reasm.earliest != core.num.U64.MAX) = true := by simp [hMax]
        have hEffMax : (if now > ip.host.now then now else ip.host.now) =
            core.cmp.impls.OrdU64.max now ip.host.now := by
          apply UScalar.eq_of_val_eq; rw [core.cmp.impls.OrdU64.max_val]
          by_cases hGt : ip.host.now < now
          · simp only [hGt, ↓reduceIte]; have : ip.host.now.val < now.val := hGt; omega
          · simp only [hGt, ↓reduceIte]; have : now.val ≤ ip.host.now.val := Nat.le_of_not_lt hGt; omega
        have hEffOk : (if now > ip.host.now then ok now else ok ip.host.now : Result U64) =
            ok (core.cmp.impls.OrdU64.max now ip.host.now) := by
          rw [← hEffMax]; split_ifs <;> rfl
        simp only [hNeMax, ↓reduceIte, hEffOk, bind_ok]
        unfold reasm.Reassembly.wake; simp only [bind_ok]
        by_cases hDue : ip.reasm.earliest ≤ core.cmp.impls.OrdU64.max now ip.host.now
        · simp only [hDue, ↓reduceIte]; exact hExpFix
        · simp only [hDue, ↓reduceIte]
    change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare (ipMem R MB) ip tick =
      ok (none, ip)
    unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare
    rw [Machines.call_time_eq, bind_ok, hWant, bind_ok]
    simp only [lift, bind_ok]
    rw [hRoutes, bind_ok]
    rcases identFuture with hZero | ⟨hAfterTick, hAfterHost⟩
    case' inl =>
      simp only [hZero, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry_apply_pair]
      rw [← hZero]
    case' inr =>
      have hNz : (ip.host.ident4_wake != 0#u64) = true := by
        have hNe : ip.host.ident4_wake ≠ 0#u64 := by
          intro hZ; have : now.val < ip.host.ident4_wake.val := hAfterTick
          rw [hZ] at this; simp at this
        simp [hNe]
      simp only [hNz, ↓reduceIte, not_le_of_gt hAfterTick, not_le_of_gt hAfterHost,
        bind_ok, uncurry_apply_pair]
    all_goals
      change (do
        let h ← Host.path_mtu_clock (ipMem R MB) ip.host now
        _) = ok (none, ip)
      rw [pathClock, bind_ok, hOwed, bind_ok, hReasm, bind_ok]
      cases head with
      | empty read => rw [read, bind_ok]
      | deferred read retry nowEq => simp [read, retry, nowEq, bind_ok]
      | retry read pending same waiting =>
        rcases waiting with rfl | ⟨due, rfl, future⟩
        · simp [read, bind_ok, pending, same]
        · have notDue := not_le_of_gt future
          simp at notDue
          simp [read, bind_ok, pending, same, notDue]

/-- Bridge the 40-tuple returned by Stage 3 of generated `Ip.prepare` to the
clean `Host` expression accepted by `prepare_ident4_fixed`. -/
theorem prepare_ident4_fields {hR : StackHost R MB} {tick : U64}
    {hId : StackHost R MB}
    (hS3Raw :
      (if hR.ident4_wake != 0#u64 then
        if hR.ident4_wake ≤ Machines.callNow tick then do
          let (_, h1) ← Host.tick (ipMem R MB) hR (Machines.callNow tick)
          ok (h1.config, h1.v4, h1.v4_len, h1.v6, h1.v6_len, h1.last4,
            h1.last6, h1.limit, h1.limit4, h1.icmp, h1.payload_max,
            h1.routes4_len, h1.routes6_len, h1.now, h1.last4_until,
            h1.last6_until, h1.routes4, h1.routes6, h1.want_wake,
            h1.redirect4_src, h1.redirect4_dst, h1.redirect4_tos,
            h1.redirect4_set, h1.redirect4_gw, h1.groups4_len, h1.groups6_len,
            h1.groups4, h1.groups6, h1.pmtu6, h1.path_mtu_entries, h1.has_pmtu4,
            h1.has_pmtu6, h1.ident4, 0#u64, h1.link_mtu6, h1.six, h1.acquiring4,
            h1.pmtu4, h1.address_limits, h1.route_limits)
        else if hR.ident4_wake ≤ hR.now then do
          let (_, h1) ← Host.tick (ipMem R MB) hR (Machines.callNow tick)
          ok (h1.config, h1.v4, h1.v4_len, h1.v6, h1.v6_len, h1.last4,
            h1.last6, h1.limit, h1.limit4, h1.icmp, h1.payload_max,
            h1.routes4_len, h1.routes6_len, h1.now, h1.last4_until,
            h1.last6_until, h1.routes4, h1.routes6, h1.want_wake,
            h1.redirect4_src, h1.redirect4_dst, h1.redirect4_tos,
            h1.redirect4_set, h1.redirect4_gw, h1.groups4_len, h1.groups6_len,
            h1.groups4, h1.groups6, h1.pmtu6, h1.path_mtu_entries, h1.has_pmtu4,
            h1.has_pmtu6, h1.ident4, 0#u64, h1.link_mtu6, h1.six, h1.acquiring4,
            h1.pmtu4, h1.address_limits, h1.route_limits)
        else
          ok (hR.config, hR.v4, hR.v4_len, hR.v6, hR.v6_len, hR.last4, hR.last6,
            hR.limit, hR.limit4, hR.icmp, hR.payload_max, hR.routes4_len,
            hR.routes6_len, hR.now, hR.last4_until, hR.last6_until, hR.routes4,
            hR.routes6, hR.want_wake, hR.redirect4_src, hR.redirect4_dst,
            hR.redirect4_tos, hR.redirect4_set, hR.redirect4_gw, hR.groups4_len,
            hR.groups6_len, hR.groups4, hR.groups6, hR.pmtu6, hR.path_mtu_entries,
            hR.has_pmtu4, hR.has_pmtu6, hR.ident4, hR.ident4_wake, hR.link_mtu6,
            hR.six, hR.acquiring4, hR.pmtu4, hR.address_limits, hR.route_limits)
      else
        ok (hR.config, hR.v4, hR.v4_len, hR.v6, hR.v6_len, hR.last4, hR.last6,
          hR.limit, hR.limit4, hR.icmp, hR.payload_max, hR.routes4_len,
          hR.routes6_len, hR.now, hR.last4_until, hR.last6_until, hR.routes4,
          hR.routes6, hR.want_wake, hR.redirect4_src, hR.redirect4_dst,
          hR.redirect4_tos, hR.redirect4_set, hR.redirect4_gw, hR.groups4_len,
          hR.groups6_len, hR.groups4, hR.groups6, hR.pmtu6, hR.path_mtu_entries,
          hR.has_pmtu4, hR.has_pmtu6, hR.ident4, hR.ident4_wake, hR.link_mtu6,
          hR.six, hR.acquiring4, hR.pmtu4, hR.address_limits, hR.route_limits)) =
      ok (hId.config, hId.v4, hId.v4_len, hId.v6, hId.v6_len, hId.last4, hId.last6,
        hId.limit, hId.limit4, hId.icmp, hId.payload_max, hId.routes4_len,
        hId.routes6_len, hId.now, hId.last4_until, hId.last6_until, hId.routes4,
        hId.routes6, hId.want_wake, hId.redirect4_src, hId.redirect4_dst,
        hId.redirect4_tos, hId.redirect4_set, hId.redirect4_gw, hId.groups4_len,
        hId.groups6_len, hId.groups4, hId.groups6, hId.pmtu6, hId.path_mtu_entries,
        hId.has_pmtu4, hId.has_pmtu6, hId.ident4, hId.ident4_wake, hId.link_mtu6,
        hId.six, hId.acquiring4, hId.pmtu4, hId.address_limits, hId.route_limits)) :
    hId = { hR with now := hId.now, ident4_wake := hId.ident4_wake } ∧
    hR.now.val ≤ hId.now.val ∧
    max (Machines.callNow tick).val hId.now.val = max (Machines.callNow tick).val hR.now.val ∧
    (hId.ident4_wake = 0#u64 ∨
      (Machines.callNow tick < hId.ident4_wake ∧ hId.now < hId.ident4_wake)) := by
  have hOfTup : ∀ (a b : StackHost R MB),
      (a.config, a.v4, a.v4_len, a.v6, a.v6_len, a.last4, a.last6,
        a.limit, a.limit4, a.icmp, a.payload_max, a.routes4_len,
        a.routes6_len, a.now, a.last4_until, a.last6_until, a.routes4,
        a.routes6, a.want_wake, a.redirect4_src, a.redirect4_dst,
        a.redirect4_tos, a.redirect4_set, a.redirect4_gw, a.groups4_len,
        a.groups6_len, a.groups4, a.groups6, a.pmtu6, a.path_mtu_entries,
        a.has_pmtu4, a.has_pmtu6, a.ident4, a.ident4_wake, a.link_mtu6,
        a.six, a.acquiring4, a.pmtu4, a.address_limits, a.route_limits) =
      (b.config, b.v4, b.v4_len, b.v6, b.v6_len, b.last4, b.last6,
        b.limit, b.limit4, b.icmp, b.payload_max, b.routes4_len,
        b.routes6_len, b.now, b.last4_until, b.last6_until, b.routes4,
        b.routes6, b.want_wake, b.redirect4_src, b.redirect4_dst,
        b.redirect4_tos, b.redirect4_set, b.redirect4_gw, b.groups4_len,
        b.groups6_len, b.groups4, b.groups6, b.pmtu6, b.path_mtu_entries,
        b.has_pmtu4, b.has_pmtu6, b.ident4, b.ident4_wake, b.link_mtu6,
        b.six, b.acquiring4, b.pmtu4, b.address_limits, b.route_limits) → a = b := by
    intro a b h; cases a; cases b; simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; rfl
  apply prepare_ident4_fixed
  by_cases hNz : (hR.ident4_wake != 0#u64) = true
  · simp only [hNz, ↓reduceIte] at hS3Raw ⊢
    by_cases hC1 : hR.ident4_wake ≤ Machines.callNow tick
    · simp only [hC1, ↓reduceIte] at hS3Raw ⊢
      obtain ⟨⟨_, h1⟩, hT, hOk⟩ := Library.bind_ok_inv hS3Raw
      rw [hT, bind_ok]
      exact congrArg ok (hOfTup { h1 with ident4_wake := 0#u64 } hId (Library.ok_inj hOk))
    · simp only [hC1, ↓reduceIte] at hS3Raw ⊢
      by_cases hC2 : hR.ident4_wake ≤ hR.now
      · simp only [hC2, ↓reduceIte] at hS3Raw ⊢
        obtain ⟨⟨_, h1⟩, hT, hOk⟩ := Library.bind_ok_inv hS3Raw
        rw [hT, bind_ok]
        exact congrArg ok (hOfTup { h1 with ident4_wake := 0#u64 } hId (Library.ok_inj hOk))
      · simp only [hC2, ↓reduceIte] at hS3Raw ⊢
        exact congrArg ok (hOfTup hR hId (Library.ok_inj hS3Raw))
  · simp only [hNz, Bool.false_eq_true, ↓reduceIte] at hS3Raw ⊢
    exact congrArg ok (hOfTup hR hId (Library.ok_inj hS3Raw))

/-- Complete 7-stage postcondition of a native `(ipLayer R MB).prepare ip tick = ok (none, ip')`. -/
structure PrepareNonePost (ip ip' : StackIp R MB) (tick : U64) : Prop where
  nowLe : ip'.host.now.val ≤ max (Machines.callNow tick).val ip.host.now.val
  pmtu6Same :
    ip'.host.payload_max = ip.host.payload_max ∧
    ip'.host.has_pmtu6 = ip.host.has_pmtu6 ∧
    ip'.host.pmtu6 = ip.host.pmtu6 ∧
    ip'.host.path_mtu_entries = ip.host.path_mtu_entries
  wantFuture : ip'.host.want_wake = core.num.U64.MAX ∨
    (Machines.callNow tick < ip'.host.want_wake ∧ ip'.host.now < ip'.host.want_wake)
  routeClock : (ip'.host.routes4_len ||| ip'.host.routes6_len) ≠ 0#usize →
    Host.set_now (ipMem R MB) ip'.host (Machines.callNow tick) = ok ip'.host
  identFuture : ip'.host.ident4_wake = 0#u64 ∨
    (Machines.callNow tick < ip'.host.ident4_wake ∧ ip'.host.now < ip'.host.ident4_wake)
  pathClock : Host.path_mtu_clock (ipMem R MB) ip'.host (Machines.callNow tick) = ok ip'.host
  reasmFixed :
    (ip'.reasm.earliest = core.num.U64.MAX ∨
      (Machines.callNow tick < ip'.reasm.earliest ∧ ip'.host.now < ip'.reasm.earliest)) ∨
    Ip.expire (ipMem R MB) ip' (core.cmp.impls.OrdU64.max (Machines.callNow tick) ip'.host.now) = ok ip'
  head : IpPrepareQuietHead ip' (core.cmp.impls.OrdU64.max (Machines.callNow tick) ip'.host.now)
  owedNoReasm :
    (ip.reasm.earliest = core.num.U64.MAX ∨
      max (Machines.callNow tick).val ip.host.now.val < ip.reasm.earliest.val) →
    (ip'.reasm.earliest = core.num.U64.MAX ∨
      (Machines.callNow tick < ip'.reasm.earliest ∧ ip'.host.now < ip'.reasm.earliest)) ∧
    (ip'.host.icmp.len ≠ 0#usize →
      Host.settle_owed (ipMem R MB) ip'.host (Machines.callNow tick) = ok ip'.host)
  owedOfFloor :
    IpIcmpRingWf ip.host.icmp → IpPmtu6Floor ip.host →
    ip'.host.icmp.len ≠ 0#usize →
    Host.settle_owed (ipMem R MB) ip'.host (Machines.callNow tick) = ok ip'.host
  reasmFutureOfCons :
    ReasmSlotsConsistent ip.reasm →
    max (Machines.callNow tick).val ip.host.now.val < U64.max - 1 →
    ip'.reasm.earliest = core.num.U64.MAX ∨
      (Machines.callNow tick < ip'.reasm.earliest ∧ ip'.host.now < ip'.reasm.earliest)

/-- Extract the full 7-stage postcondition from `(ipLayer R MB).prepare ip tick = ok (none, ip')`. -/
theorem prepare_none_post
    {ip ip' : StackIp R MB} {tick : U64}
    (hWantBound : ip.host.want_wake = 0#u64 →
      max (Machines.callNow tick).val ip.host.now.val < U64.max - 1)
    (hNowLt : ip.host.now.val < U64.max)
    (hPrep : (ipLayer R MB).prepare ip tick = ok (none, ip')) :
    PrepareNonePost ip ip' tick := by
  change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare (ipMem R MB) ip tick =
    ok (none, ip') at hPrep
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare at hPrep
  rw [Machines.call_time_eq, bind_ok] at hPrep
  obtain ⟨ww1, hWW, hPrep⟩ := Library.bind_ok_inv hPrep
  have hWWPost := prepare_want_wake_fixed hWantBound hWW
  obtain ⟨rMask, hrMask, hPrep⟩ := Library.bind_ok_inv hPrep
  cases Library.ok_inj hrMask
  obtain ⟨hR, hStage2, hPrep⟩ := Library.bind_ok_inv hPrep
  have hS2 : hR.want_wake = ww1 ∧ hR.ident4_wake = ip.host.ident4_wake ∧
      hR.routes4_len = ip.host.routes4_len ∧ hR.routes6_len = ip.host.routes6_len ∧
      hR.has_pmtu4 = ip.host.has_pmtu4 ∧ hR.has_pmtu6 = ip.host.has_pmtu6 ∧
      hR.pmtu6 = ip.host.pmtu6 ∧ hR.path_mtu_entries = ip.host.path_mtu_entries ∧
      hR.payload_max = ip.host.payload_max ∧ hR.config = ip.host.config ∧
      hR.icmp = ip.host.icmp ∧
      hR.now.val ≤ max (Machines.callNow tick).val ip.host.now.val ∧
      hR.now.val < U64.max ∧
      ((hR.routes4_len ||| hR.routes6_len) ≠ 0#usize →
        hR.now = Machines.callNow tick ∧
        Machines.callNow tick < hR.last4_until ∧
        Machines.callNow tick < hR.last6_until) := by
    by_cases hRt : (ip.host.routes4_len ||| ip.host.routes6_len) = 0#usize
    · simp only [hRt, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, ok.injEq] at hStage2
      subst hStage2
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        Nat.le_max_right _ _, hNowLt, fun h => (h hRt).elim⟩
    · have hNe : ((ip.host.routes4_len ||| ip.host.routes6_len) != 0#usize) = true := by simp [hRt]
      simp only [hNe, ↓reduceIte] at hStage2
      obtain ⟨hN, h4, h6, hW, hId, hR4, hR6, hP4, hP6, hPm, hPe, hMx, hCfg, hIc, _⟩ :=
        host_set_now_fixed hStage2
      exact ⟨hW, hId, hR4, hR6, hP4, hP6, hPm, hPe, hMx, hCfg, hIc,
        by rw [hN]; exact Nat.le_max_left _ _, by rw [hN]; exact callNow_lt_u64_max' tick,
        fun _ => ⟨hN, h4, h6⟩⟩
  obtain ⟨hS2Want, _, _, _, _, hS2P6, hS2Pmtu6, hS2PmtuEnt, hS2Payload, _, hS2Icmp,
    hS2NowLe, hS2NowLt, hS2Routes⟩ := hS2
  obtain ⟨tup, hS3Raw, hPrep⟩ := Library.bind_ok_inv hPrep
  rcases tup with ⟨c, t, i2, t1, i3, p, t2, l, l1, i4, p1, i5, i6, i7, i8, i9, t3, t4, i10,
    i11, i12, i13, b, i14, i15, i16, a, a1, t5, p2, b1, b2, i17, i18, i19, c1,
    a2, t6, p3, p4⟩
  obtain ⟨hId, hIdDef⟩ : ∃ h : StackHost R MB, h =
      { config := c, v4 := t, v4_len := i2, v6 := t1, v6_len := i3, last4 := p, last6 := t2,
        limit := l, limit4 := l1, icmp := i4, payload_max := p1, routes4_len := i5,
        routes6_len := i6, now := i7, last4_until := i8, last6_until := i9, routes4 := t3,
        routes6 := t4, want_wake := i10, redirect4_src := i11, redirect4_dst := i12,
        redirect4_tos := i13, redirect4_set := b, redirect4_gw := i14, groups4_len := i15,
        groups6_len := i16, groups4 := a, groups6 := a1, pmtu6 := t5, path_mtu_entries := p2,
        has_pmtu4 := b1, has_pmtu6 := b2, ident4 := i17, ident4_wake := i18, link_mtu6 := i19,
        six := c1, acquiring4 := a2, pmtu4 := t6, address_limits := p3, route_limits := p4 } :=
    ⟨_, rfl⟩
  simp only [uncurry_apply_pair] at hPrep
  rw [← hIdDef] at hPrep
  obtain ⟨hIdEq, hIdNowGe, hIdMax, hIdFut⟩ :=
    prepare_ident4_fields (hId := hId) (by rw [hIdDef]; exact hS3Raw)
  obtain ⟨hPmtu, hStage4, hPrep⟩ := Library.bind_ok_inv hPrep
  obtain ⟨hPmtuEq, hPmtuNowGe, hPmtuMax, hPmtuClk, _⟩ := path_mtu_clock_fixed hStage4
  have hPmtuNowLt : hPmtu.now.val < U64.max := by
    have hCallLt := callNow_lt_u64_max' tick
    have hPmtuMaxR : max (Machines.callNow tick).val hPmtu.now.val =
        max (Machines.callNow tick).val hR.now.val := hPmtuMax.trans hIdMax
    omega
  obtain ⟨hOwed, hStage5, hPrep⟩ := Library.bind_ok_inv hPrep
  have hS5 : hOwed = { hPmtu with icmp := hOwed.icmp, now := hOwed.now } ∧
      hPmtu.now.val ≤ hOwed.now.val ∧
      max (Machines.callNow tick).val hOwed.now.val = max (Machines.callNow tick).val hPmtu.now.val ∧
      hOwed.now.val < U64.max ∧
      (hOwed.icmp.len ≠ 0#usize →
        ∃ entries,
          (do
            let count := if hOwed.has_pmtu6 then hOwed.path_mtu_entries.2 else 0#usize
            let s ← (ipMem R MB).coreconvertAsRefSelf_PathMtu6SlicePmtu6Inst.as_ref hOwed.pmtu6
            core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Pmtu6) s
              { «end» := count }) = ok entries ∧
          IpHeadFitsAt (ipMem R MB) hOwed.icmp entries hOwed.payload_max.2
            (core.cmp.impls.OrdU64.max (Machines.callNow tick) hOwed.now)
            hOwed.config.path_mtu_expiry_ms.2 ∧
          Host.settle_owed (ipMem R MB) hOwed (Machines.callNow tick) = ok hOwed) ∧
      (IpIcmpRingWf ip.host.icmp → IpIcmpRingWf hOwed.icmp) := by
    by_cases hIcZ : hPmtu.icmp.len = 0#usize
    · simp only [hIcZ, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, ok.injEq] at hStage5
      subst hStage5
      refine ⟨rfl, le_rfl, rfl, hPmtuNowLt, fun h => (h hIcZ).elim, fun hWf => ?_⟩
      rw [hPmtuEq, hIdEq]; dsimp only; rw [hS2Icmp]; exact hWf
    · have hNe : (hPmtu.icmp.len != 0#usize) = true := by simp [hIcZ]
      simp only [hNe, ↓reduceIte] at hStage5
      obtain ⟨hEq5, hGe5, hMax5, hLt5, ⟨ent, hSl, hFit⟩, hFix5⟩ :=
        host_settle_owed_post hPmtuNowLt hStage5
      refine ⟨hEq5, hGe5, hMax5, hLt5, fun _ => ⟨ent, hSl, hFit, hFix5⟩, fun hWf => ?_⟩
      apply host_settle_owed_keeps_ringWf _ hStage5
      rw [hPmtuEq, hIdEq]; dsimp only; rw [hS2Icmp]; exact hWf
  have hOwedFrame : IpExpireHostFrame hId hOwed := by
    rw [hS5.1, hPmtuEq]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hOwedMaxEq : max (Machines.callNow tick).val hOwed.now.val =
      max (Machines.callNow tick).val hR.now.val := by
    rw [hS5.2.2.1, hPmtuMax, hIdMax]
  have hOwedEffLe : max (Machines.callNow tick).val hOwed.now.val ≤
      max (Machines.callNow tick).val ip.host.now.val := by
    rw [hOwedMaxEq]; omega
  obtain ⟨self1, hStage6, hStage7⟩ := Library.bind_ok_inv hPrep
  obtain ⟨hIpEq, hHead⟩ := ip_prepare_tail_quiet_head hStage7
  subst hIpEq
  let eff6 : U64 := core.cmp.impls.OrdU64.max (Machines.callNow tick) hOwed.now
  have hEff6Val : eff6.val = max (Machines.callNow tick).val hOwed.now.val :=
    core.cmp.impls.OrdU64.max_val _ _
  have hEff6Lt : eff6.val < U64.max := by
    have hCallLt := callNow_lt_u64_max' tick; have := hS5.2.2.2.1; omega
  have hEff6Choice : (if Machines.callNow tick > hOwed.now then ok (Machines.callNow tick) else ok hOwed.now : Result U64) =
      ok eff6 := by
    have hEq : (if Machines.callNow tick > hOwed.now then Machines.callNow tick else hOwed.now) = eff6 := by
      apply UScalar.eq_of_val_eq; rw [hEff6Val]
      by_cases hGt : hOwed.now < Machines.callNow tick
      · simp only [hGt, ↓reduceIte]; have : hOwed.now.val < (Machines.callNow tick).val := hGt; omega
      · simp only [hGt, ↓reduceIte]; have : (Machines.callNow tick).val ≤ hOwed.now.val := Nat.le_of_not_lt hGt; omega
    rw [← hEq]; split_ifs <;> rfl
  have hS6 : IpExpireHostFrame hOwed ip'.host ∧
      hOwed.now.val ≤ ip'.host.now.val ∧
      max (Machines.callNow tick).val ip'.host.now.val = max (Machines.callNow tick).val hOwed.now.val ∧
      ((ip'.reasm.earliest = core.num.U64.MAX ∨
        (Machines.callNow tick < ip'.reasm.earliest ∧ ip'.host.now < ip'.reasm.earliest)) ∨
        Ip.expire (ipMem R MB) ip' (core.cmp.impls.OrdU64.max (Machines.callNow tick) ip'.host.now) = ok ip') ∧
      ((ip.reasm.earliest = core.num.U64.MAX ∨
        max (Machines.callNow tick).val ip.host.now.val < ip.reasm.earliest.val) →
        ip' = { ip with host := hOwed } ∧
        (ip'.reasm.earliest = core.num.U64.MAX ∨
          (Machines.callNow tick < ip'.reasm.earliest ∧ ip'.host.now < ip'.reasm.earliest))) ∧
      (IpIcmpRingWf ip.host.icmp → IpPmtu6Floor ip.host →
        ip'.host.icmp.len ≠ 0#usize →
        Host.settle_owed (ipMem R MB) ip'.host (Machines.callNow tick) = ok ip'.host) ∧
      (ReasmSlotsConsistent ip.reasm →
        max (Machines.callNow tick).val ip.host.now.val < U64.max - 1 →
        ip'.reasm.earliest = core.num.U64.MAX ∨
          (Machines.callNow tick < ip'.reasm.earliest ∧ ip'.host.now < ip'.reasm.earliest)) := by
    by_cases hEMax : ip.reasm.earliest = core.num.U64.MAX
    · simp only [hEMax, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, ok.injEq] at hStage6
      subst hStage6
      exact ⟨.refl hOwed, le_rfl, rfl, Or.inl (Or.inl hEMax),
        fun _ => ⟨rfl, Or.inl hEMax⟩,
        fun _ _ hNe => (hS5.2.2.2.2.1 hNe).choose_spec.2.2,
        fun _ _ => Or.inl hEMax⟩
    · have hENe : (ip.reasm.earliest != core.num.U64.MAX) = true := by simp [hEMax]
      simp only [hENe, ↓reduceIte, hEff6Choice, bind_ok] at hStage6
      unfold reasm.Reassembly.wake at hStage6; simp only [bind_ok] at hStage6
      by_cases hDue : ip.reasm.earliest ≤ eff6
      · simp only [hDue, ↓reduceIte] at hStage6
        have hNotSkip : ¬ (ip.reasm.earliest = core.num.U64.MAX ∨
            max (Machines.callNow tick).val ip.host.now.val < ip.reasm.earliest.val) := by
          rintro (hM | hLt)
          · exact hEMax hM
          · have : ip.reasm.earliest.val ≤ eff6.val := hDue; omega
        obtain ⟨hFr6, hNow6, _, _, _, _, _, _, hFix6, _⟩ :=
          ip_expire_post (entries := hOwed.pmtu6.to_slice) hEff6Lt hStage6
        have hNowGe6 : hOwed.now.val ≤ ip'.host.now.val := by
          rcases hNow6 with hEq | hEq <;> [rw [hEq]; (rw [hEq, hEff6Val]; exact Nat.le_max_right _ _)]
        have hMax6 : max (Machines.callNow tick).val ip'.host.now.val =
            max (Machines.callNow tick).val hOwed.now.val := by
          rcases hNow6 with hEq | hEq <;> [rw [hEq]; (rw [hEq, hEff6Val]; omega)]
        have hEff6Eq : core.cmp.impls.OrdU64.max (Machines.callNow tick) ip'.host.now = eff6 := by
          apply UScalar.eq_of_val_eq; rw [core.cmp.impls.OrdU64.max_val, hEff6Val]; exact hMax6
        refine ⟨hFr6, hNowGe6, hMax6, Or.inr (hEff6Eq.symm ▸ hFix6),
          fun h => (hNotSkip h).elim, ?_, ?_⟩
        · intro hWf hFloor hNe
          have hFloorR : IpPmtu6Floor hR :=
            ⟨by rw [hS2Payload]; exact hFloor.payloadFloor,
             by rw [hS2Payload]; exact hFloor.payloadAdd,
             fun hp => by rw [hS2PmtuEnt, hS2Pmtu6]; exact hFloor.pmtu6Entries (by rw [← hS2P6]; exact hp)⟩
          have hFloorId : IpPmtu6Floor hId := by
            rw [hIdEq]; exact ⟨hFloorR.payloadFloor, hFloorR.payloadAdd, hFloorR.pmtu6Entries⟩
          have hFloorOwed : IpPmtu6Floor hOwed := hOwedFrame.pmtu6Floor hFloorId
          obtain ⟨ent, hSlOwed, hEntFloor⟩ := pmtu6_slice_of_floor hFloorOwed
          have hHeadOwed : IpHeadFitsAt (ipMem R MB) hOwed.icmp ent hOwed.payload_max.2 eff6
              hOwed.config.path_mtu_expiry_ms.2 := by
            by_cases hZ : hOwed.icmp.len = 0#usize
            · exact Or.inl hZ
            · obtain ⟨ent', hSl', hFit', _⟩ := hS5.2.2.2.2.1 hZ
              cases Library.ok_inj (hSl'.symm.trans hSlOwed); exact hFit'
          obtain ⟨_, _, _, _, _, _, _, _, _, hKeepHead⟩ :=
            ip_expire_post (entries := ent) hEff6Lt hStage6
          obtain ⟨_, hHead1⟩ := hKeepHead hFloorOwed hEntFloor (hS5.2.2.2.2.2 hWf) hHeadOwed
          have hSlSelf1 :
              (do
                let count := if ip'.host.has_pmtu6 then ip'.host.path_mtu_entries.2 else 0#usize
                let s ← (ipMem R MB).coreconvertAsRefSelf_PathMtu6SlicePmtu6Inst.as_ref ip'.host.pmtu6
                core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Pmtu6) s
                  { «end» := count }) = ok ent := by
            rw [hFr6.has_pmtu6, hFr6.path_mtu_entries, hFr6.pmtu6]; exact hSlOwed
          rw [← hEff6Eq] at hHead1
          exact host_settle_owed_fixed_of_headFits hSlSelf1 hHead1
        · intro hCons hEffLt
          have hGt : eff6.val < ip'.reasm.earliest.val :=
            ip_expire_earliest_gt (s := { ip with host := hOwed }) hCons
              (by rw [hEff6Val]; omega) hStage6
          exact Or.inr ⟨show (Machines.callNow tick).val < ip'.reasm.earliest.val by omega,
            show ip'.host.now.val < ip'.reasm.earliest.val by omega⟩
      · simp only [hDue, ↓reduceIte, ok.injEq] at hStage6
        subst hStage6
        have hLt : eff6.val < ip.reasm.earliest.val := Nat.lt_of_not_ge hDue
        have hFut : Machines.callNow tick < ip.reasm.earliest ∧ hOwed.now < ip.reasm.earliest :=
          ⟨show (Machines.callNow tick).val < ip.reasm.earliest.val by omega,
           show hOwed.now.val < ip.reasm.earliest.val by omega⟩
        exact ⟨.refl hOwed, le_rfl, rfl, Or.inl (Or.inr hFut),
          fun _ => ⟨rfl, Or.inr hFut⟩,
          fun _ _ hNe => (hS5.2.2.2.2.1 hNe).choose_spec.2.2,
          fun _ _ => Or.inr hFut⟩
  have hAllFrame : IpExpireHostFrame hId ip'.host := hOwedFrame.trans hS6.1
  have hFinalMax : max (Machines.callNow tick).val ip'.host.now.val =
      max (Machines.callNow tick).val hR.now.val := hS6.2.2.1.trans hOwedMaxEq
  have hFinalNowLe : ip'.host.now.val ≤ max (Machines.callNow tick).val ip.host.now.val := by omega
  have hPmtu6Same : ip'.host.payload_max = ip.host.payload_max ∧
      ip'.host.has_pmtu6 = ip.host.has_pmtu6 ∧
      ip'.host.pmtu6 = ip.host.pmtu6 ∧
      ip'.host.path_mtu_entries = ip.host.path_mtu_entries :=
    ⟨hAllFrame.payload_max.trans (by rw [hIdEq]; exact hS2Payload),
     hAllFrame.has_pmtu6.trans (by rw [hIdEq]; exact hS2P6),
     hAllFrame.pmtu6.trans (by rw [hIdEq]; exact hS2Pmtu6),
     hAllFrame.path_mtu_entries.trans (by rw [hIdEq]; exact hS2PmtuEnt)⟩
  refine ⟨hFinalNowLe, hPmtu6Same, ?_, ?_, ?_, ?_, hS6.2.2.2.1, hHead, ?_,
    hS6.2.2.2.2.2.1, hS6.2.2.2.2.2.2⟩
  · have hWantEq : ip'.host.want_wake = ww1 :=
      hAllFrame.want_wake.trans (by rw [hIdEq]; exact hS2Want)
    rcases hWWPost with hM | ⟨hT, hAll⟩
    · exact Or.inl (hWantEq.trans hM)
    · rw [hWantEq]; exact Or.inr ⟨hT, hAll ip'.host.now hFinalNowLe⟩
  · intro hRt
    have hR4Eq : ip'.host.routes4_len = hR.routes4_len := hAllFrame.routes4_len.trans (by rw [hIdEq])
    have hR6Eq : ip'.host.routes6_len = hR.routes6_len := hAllFrame.routes6_len.trans (by rw [hIdEq])
    have hRtR : (hR.routes4_len ||| hR.routes6_len) ≠ 0#usize := by rw [← hR4Eq, ← hR6Eq]; exact hRt
    obtain ⟨hNowR, h4R, h6R⟩ := hS2Routes hRtR
    have hNowFinal : ip'.host.now = Machines.callNow tick := by
      apply UScalar.eq_of_val_eq
      have hGe : hR.now.val ≤ ip'.host.now.val := by omega
      have hLe : ip'.host.now.val ≤ max (Machines.callNow tick).val hR.now.val := by omega
      rw [hNowR] at hGe hLe; omega
    have hL4Eq : ip'.host.last4_until = hR.last4_until := hAllFrame.last4_until.trans (by rw [hIdEq])
    have hL6Eq : ip'.host.last6_until = hR.last6_until := hAllFrame.last6_until.trans (by rw [hIdEq])
    exact host_set_now_fixed_of_fields hNowFinal (hL4Eq.symm ▸ h4R) (hL6Eq.symm ▸ h6R)
  · rcases hIdFut with hZ | ⟨hT, hH⟩
    · exact Or.inl (hAllFrame.ident4_wake.trans hZ)
    · rw [hAllFrame.ident4_wake]
      have hMaxId : max (Machines.callNow tick).val ip'.host.now.val =
          max (Machines.callNow tick).val hId.now.val :=
        (hS6.2.2.1.trans hS5.2.2.1).trans hPmtuMax
      have hTV : (Machines.callNow tick).val < hId.ident4_wake.val := hT
      have hHV : hId.now.val < hId.ident4_wake.val := hH
      exact Or.inr ⟨hT, show ip'.host.now.val < hId.ident4_wake.val by omega⟩
  · apply path_mtu_clock_fixed_of_clock
    intro hOr
    have hOrPmtu : hPmtu.has_pmtu4 = true ∨ hPmtu.has_pmtu6 = true := by
      rwa [hS6.1.has_pmtu4, hS6.1.has_pmtu6, hS5.1] at hOr
    have hLe := hPmtuClk hOrPmtu; omega
  · intro hNoReasm
    obtain ⟨hSelfEq, hFut⟩ := hS6.2.2.2.2.1 hNoReasm
    refine ⟨hFut, fun hNe => ?_⟩
    have hHostEq : ip'.host = hOwed := congrArg (fun x => x.host) hSelfEq
    rw [hHostEq] at hNe ⊢
    exact (hS5.2.2.2.2.1 hNe).choose_spec.2.2

end StagePost

#print axioms ip_prepare_fixed_of_stages
#print axioms prepare_ident4_fields
#print axioms prepare_none_post

end StackGlue.Poll
