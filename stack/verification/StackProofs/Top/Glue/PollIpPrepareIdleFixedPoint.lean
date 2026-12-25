import StackProofs.Top.Glue.PollIpPrepareIdlePost
import IpLayer.Step.Prepare
import StackProofs.Effect.Time.MaxInstantMs

/-! Same-tick fixed point for native `Ip.prepare` returning `none`:

If `(ipLayer R MB).prepare ip tick = ok (none, ip')`, then a second same-tick
`(ipLayer R MB).prepare ip' tick` returns `ok (none, ip')` and preserves `ip'`
verbatim, covering installed static routes (`routes4_len ||| routes6_len ≠ 0`),
deferred or retry-waiting ICMP heads, and active reassembly expiry.

Exact obstructions documented and kept in the weakest branches that need them:
1. Clock-end `want_wake = 0#u64`: when `max (callNow tick) ip.host.now ≥ U64.max - 1`,
   the first `prepare` sets `want_wake := U64.max - 1` and the second overwrites it to
   `U64.MAX` (`ip_prepare_idle_not_fixed_point_at_clock_end`).
2. Unbounded `ip.host.now = U64.MAX`: `Ip.end_slot` clamps `host.now` to `U64.max - 1`.
3. Active `Ip.expire` pushing an ICMP Time Exceeded message after `Host.settle_owed`:
   kept separate from the idle-reassembly case (`ip_prepare_idle_fixed_point_no_reasm_due`,
   which needs zero ring/PMTU/reassembly invariants) and discharged by minimal native
   `IpIcmpRingWf` and `IpPmtu6Floor` in `ip_prepare_idle_fixed_point_native`.
4. Poll-clock specializations (`tick ≤ facade.MAX_INSTANT_MS ∧ ip.host.now.val ≤ tick.val`)
   discharge both clock bounds automatically, and `IpLayerExpire.PreparePost` / `IpInv`
   forms upgrade directly to `PollEgressNetworkQuiet.IpPrepareQuietAt`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open StackDriven.Prepare (ipLayer)
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

private abbrev StackIp (R MB : Usize) := StackDriven.IpState R MB

private theorem poll_clock_bounds {tick hnow : U64}
    (hMax : tick ≤ facade.MAX_INSTANT_MS) (hLe : hnow.val ≤ tick.val) :
    max (Machines.callNow tick).val hnow.val < U64.max - 1 ∧ hnow.val < U64.max := by
  have hT : tick.val ≤ facade.MAX_INSTANT_MS.val := hMax
  have hM : facade.MAX_INSTANT_MS.val = 9223372036854775 := by
    simp only [StackTime.max_instant_ms_eq]; rfl
  rw [Machines.callNow_val, U64.max_eq]; omega

/-! ## Section 1: Weakest Idle-Reassembly & Empty-ICMP Native Fixed Points -/

section WeakestNative

variable {R MB : Usize}

/-- Weakest native same-tick fixed point when reassembly is idle at `tick`:
covers arbitrary installed static routes (`routes4_len ||| routes6_len ≠ 0`) and
any deferred or retry-waiting ICMP head, with ZERO `IpInv`, ring-buffer, PMTU6,
or reassembly-table invariants. -/
theorem ip_prepare_idle_fixed_point_no_reasm_due
    {ip ip' : StackIp R MB} {tick : U64}
    (hWantBound : ip.host.want_wake = 0#u64 →
      max (Machines.callNow tick).val ip.host.now.val < U64.max - 1)
    (hNowLt : ip.host.now.val < U64.max)
    (hNoReasm : ip.reasm.earliest = core.num.U64.MAX ∨
      max (Machines.callNow tick).val ip.host.now.val < ip.reasm.earliest.val)
    (hPrep : (ipLayer R MB).prepare ip tick = ok (none, ip')) :
    IpPrepareQuietAt ip' tick ∧ (ipLayer R MB).prepare ip' tick = ok (none, ip') := by
  have hPost := prepare_none_post hWantBound hNowLt hPrep
  obtain ⟨hReasmFut, hOwed⟩ := hPost.owedNoReasm hNoReasm
  have hQuiet : IpPrepareQuietAt ip' tick :=
    ⟨hPost.wantFuture, hPost.routeClock, hPost.identFuture, hPost.pathClock,
      hOwed, hReasmFut, hPost.head⟩
  exact ⟨hQuiet, hQuiet.prepare_none⟩

/-- Native same-tick fixed point whenever the returned ICMP queue is empty
(even WITH active reassembly expiry and installed static routes), requiring
zero ring-buffer, PMTU6, or reassembly-table invariants. -/
theorem ip_prepare_idle_fixed_point_empty_icmp
    {ip ip' : StackIp R MB} {tick : U64}
    (hWantBound : ip.host.want_wake = 0#u64 →
      max (Machines.callNow tick).val ip.host.now.val < U64.max - 1)
    (hNowLt : ip.host.now.val < U64.max)
    (hPrep : (ipLayer R MB).prepare ip tick = ok (none, ip'))
    (hEmpty : ip'.host.icmp.len = 0#usize) :
    (ipLayer R MB).prepare ip' tick = ok (none, ip') := by
  have hPost := prepare_none_post hWantBound hNowLt hPrep
  exact ip_prepare_fixed_of_stages hPost.wantFuture hPost.routeClock hPost.identFuture
    hPost.pathClock (fun h => (h hEmpty).elim) hPost.reasmFixed hPost.head

end WeakestNative

/-! ## Section 2: General Native Fixed Point (Static Routes, Deferred/Retry ICMP, Active Expiry) -/

section FullNative

variable {R MB : Usize}

/-- Full native same-tick fixed point for `(ipLayer R MB).prepare` returning `none`:
covers arbitrary installed static routes, actual deferred or retry-waiting ICMP
heads, and active reassembly expiry (including IPv4/IPv6 Time Exceeded pushes),
requiring no `IpInv`, no `routes4Empty`/`routes6Empty`, and no `ReasmSlotsConsistent`. -/
theorem ip_prepare_idle_fixed_point_native
    {ip ip' : StackIp R MB} {tick : U64}
    (hWantBound : ip.host.want_wake = 0#u64 →
      max (Machines.callNow tick).val ip.host.now.val < U64.max - 1)
    (hNowLt : ip.host.now.val < U64.max)
    (hRing : IpIcmpRingWf ip.host.icmp)
    (hFloor : IpPmtu6Floor ip.host)
    (hPrep : (ipLayer R MB).prepare ip tick = ok (none, ip')) :
    (ipLayer R MB).prepare ip' tick = ok (none, ip') ∧
      IpPrepareQuietHead ip' (core.cmp.impls.OrdU64.max (Machines.callNow tick) ip'.host.now) ∧
      ip'.host.now.val ≤ max (Machines.callNow tick).val ip.host.now.val := by
  have hPost := prepare_none_post hWantBound hNowLt hPrep
  exact ⟨ip_prepare_fixed_of_stages hPost.wantFuture hPost.routeClock hPost.identFuture
    hPost.pathClock (hPost.owedOfFloor hRing hFloor) hPost.reasmFixed hPost.head,
    hPost.head, hPost.nowLe⟩

/-- Upgrade `ip_prepare_idle_fixed_point_native` to full `IpPrepareQuietAt ip' tick`
when `ReasmSlotsConsistent` and `max (callNow tick) ip.host.now < U64.max - 1` hold,
still covering arbitrary installed static routes and deferred/retry-waiting ICMP heads. -/
theorem ipPrepareQuietAt_of_prepare_none_native
    {ip ip' : StackIp R MB} {tick : U64}
    (hEffLt : max (Machines.callNow tick).val ip.host.now.val < U64.max - 1)
    (hRing : IpIcmpRingWf ip.host.icmp)
    (hFloor : IpPmtu6Floor ip.host)
    (hCons : ReasmSlotsConsistent ip.reasm)
    (hPrep : (ipLayer R MB).prepare ip tick = ok (none, ip')) :
    IpPrepareQuietAt ip' tick ∧ (ipLayer R MB).prepare ip' tick = ok (none, ip') := by
  have hNowLt : ip.host.now.val < U64.max := by rw [U64.max_eq] at hEffLt ⊢; omega
  have hPost := prepare_none_post (fun _ => hEffLt) hNowLt hPrep
  have hQuiet : IpPrepareQuietAt ip' tick :=
    ⟨hPost.wantFuture, hPost.routeClock, hPost.identFuture, hPost.pathClock,
      hPost.owedOfFloor hRing hFloor, hPost.reasmFutureOfCons hCons hEffLt, hPost.head⟩
  exact ⟨hQuiet, hQuiet.prepare_none⟩

end FullNative

/-! ## Section 3: Actual Poll-Clock Specializations (`tick ≤ MAX_INSTANT_MS`) -/

section PollClock

variable {R MB : Usize}

/-- Poll-clock idle-reassembly fixed point: discharges both clock bounds directly
from `tick ≤ facade.MAX_INSTANT_MS` and `LowerStackReady.ipClock` (`ip.host.now ≤ tick`),
covering installed static routes and deferred/retry-waiting ICMP heads with zero
ring/PMTU6/reassembly invariants. -/
theorem ip_prepare_idle_fixed_point_of_poll_clock_no_reasm
    {ip ip' : StackIp R MB} {tick : U64}
    (hMax : tick ≤ facade.MAX_INSTANT_MS)
    (hIpClock : ip.host.now.val ≤ tick.val)
    (hNoReasm : ip.reasm.earliest = core.num.U64.MAX ∨
      max (Machines.callNow tick).val ip.host.now.val < ip.reasm.earliest.val)
    (hPrep : (ipLayer R MB).prepare ip tick = ok (none, ip')) :
    IpPrepareQuietAt ip' tick ∧ (ipLayer R MB).prepare ip' tick = ok (none, ip') := by
  obtain ⟨hEffLt, hNowLt⟩ := poll_clock_bounds hMax hIpClock
  exact ip_prepare_idle_fixed_point_no_reasm_due (fun _ => hEffLt) hNowLt hNoReasm hPrep

/-- Poll-clock full native fixed point: discharges both clock bounds directly from
`tick ≤ facade.MAX_INSTANT_MS` and `LowerStackReady.ipClock`, covering installed
static routes, deferred or retry-waiting ICMP heads, and active reassembly expiry. -/
theorem ip_prepare_idle_fixed_point_of_poll_clock
    {ip ip' : StackIp R MB} {tick : U64}
    (hMax : tick ≤ facade.MAX_INSTANT_MS)
    (hIpClock : ip.host.now.val ≤ tick.val)
    (hRing : IpIcmpRingWf ip.host.icmp)
    (hFloor : IpPmtu6Floor ip.host)
    (hPrep : (ipLayer R MB).prepare ip tick = ok (none, ip')) :
    (ipLayer R MB).prepare ip' tick = ok (none, ip') ∧
      IpPrepareQuietHead ip' (core.cmp.impls.OrdU64.max (Machines.callNow tick) ip'.host.now) ∧
      ip'.host.now.val ≤ max (Machines.callNow tick).val ip.host.now.val := by
  obtain ⟨hEffLt, hNowLt⟩ := poll_clock_bounds hMax hIpClock
  exact ip_prepare_idle_fixed_point_native (fun _ => hEffLt) hNowLt hRing hFloor hPrep

/-- Poll-clock `IpPrepareQuietAt` upgrade (covering installed static routes,
deferred/retry-waiting ICMP heads, and active reassembly expiry). -/
theorem ipPrepareQuietAt_of_poll_clock
    {ip ip' : StackIp R MB} {tick : U64}
    (hMax : tick ≤ facade.MAX_INSTANT_MS)
    (hIpClock : ip.host.now.val ≤ tick.val)
    (hRing : IpIcmpRingWf ip.host.icmp)
    (hFloor : IpPmtu6Floor ip.host)
    (hCons : ReasmSlotsConsistent ip.reasm)
    (hPrep : (ipLayer R MB).prepare ip tick = ok (none, ip')) :
    IpPrepareQuietAt ip' tick ∧ (ipLayer R MB).prepare ip' tick = ok (none, ip') := by
  obtain ⟨hEffLt, _⟩ := poll_clock_bounds hMax hIpClock
  exact ipPrepareQuietAt_of_prepare_none_native hEffLt hRing hFloor hCons hPrep

end PollClock

/-! ## Section 4: `IpLayerExpire.PreparePost` & `IpInv` Reuse -/

section PreparePostReuse

variable {R MB : Usize}

/-- Reuse `IpLayerExpire.PreparePost` directly: any `PreparePost` returning `none`
under `max (callNow tick) s.host.now < U64.max - 1` and `1280 ≤ c.mtu.val`
establishes `IpPrepareQuietAt s' tick` and the exact same-tick fixed point. -/
theorem ipPrepareQuietAt_of_preparePost_none
    {c : Config} {e4 : List Cidr4} {e6 : IpLayerHost.Addresses6} {g4 : List U32} {g6 : List U128}
    {s s' : StackIp R MB} {q q' : FictionetSpec.Ip.Host.Whole.State} {tick : U64}
    {ag es : List FictionetSpec.Ip.Host.Whole.Ev} {ds : List StackBoundary.Frame}
    (P : IpLayerExpire.PreparePost (ipMem R MB) c e4 e6 g4 g6 s q tick none s' q' ag ds es)
    (hMtu6 : 1280 ≤ c.mtu.val)
    (hEffLt : max (Machines.callNow tick).val s.host.now.val < U64.max - 1) :
    IpPrepareQuietAt s' tick ∧ (ipLayer R MB).prepare s' tick = ok (none, s') := by
  have hNowLt : s.host.now.val < U64.max := by rw [U64.max_eq] at hEffLt ⊢; omega
  have hPost := prepare_none_post (fun _ => hEffLt) hNowLt P.prepare_eq
  have hRing : IpIcmpRingWf s.host.icmp := ipIcmpRingWf_of_owes P.owed_before
  have hFloorAfter : IpPmtu6Floor s'.host := ipPmtu6Floor_of_ipInv P.inv hMtu6
  obtain ⟨hPm, hP6, hTab, hEnt⟩ := hPost.pmtu6Same
  have hFloorBefore : IpPmtu6Floor s.host :=
    ⟨hPm ▸ hFloorAfter.payloadFloor, hPm ▸ hFloorAfter.payloadAdd,
     fun hp => hEnt ▸ hTab ▸ hFloorAfter.pmtu6Entries (hP6.symm ▸ hp)⟩
  have hReasmFut : s'.reasm.earliest = core.num.U64.MAX ∨
      (Machines.callNow tick < s'.reasm.earliest ∧ s'.host.now < s'.reasm.earliest) := by
    have hGt := P.earliest_gt (by rw [Machines.callNow_val] at hEffLt; exact hEffLt)
    have hNowLe := hPost.nowLe
    have hCallVal := Machines.callNow_val tick
    exact Or.inr ⟨show (Machines.callNow tick).val < s'.reasm.earliest.val by omega,
      show s'.host.now.val < s'.reasm.earliest.val by omega⟩
  have hQuiet : IpPrepareQuietAt s' tick :=
    ⟨hPost.wantFuture, hPost.routeClock, hPost.identFuture, hPost.pathClock,
      hPost.owedOfFloor hRing hFloorBefore, hReasmFut, hPost.head⟩
  exact ⟨hQuiet, hQuiet.prepare_none⟩

/-- Direct `IpInv` specialization: requires only `IpInv`, `1280 ≤ c.mtu.val`,
and `max (callNow tick) s.host.now < U64.max - 1` (no `ReasmV6Inv` or `hunfq`). -/
theorem ip_prepare_idle_fixed_point_of_ipInv
    {c : Config} {e4 : List Cidr4} {e6 : IpLayerHost.Addresses6} {g4 : List U32} {g6 : List U128}
    {s s' : StackIp R MB} {q : FictionetSpec.Ip.Host.Whole.State} {tick : U64}
    (hInv : IpLayerSend.IpInv (ipMem R MB) c e4 e6 g4 g6 s q)
    (hMtu6 : 1280 ≤ c.mtu.val)
    (hEffLt : max (Machines.callNow tick).val s.host.now.val < U64.max - 1)
    (hPrep : (ipLayer R MB).prepare s tick = ok (none, s')) :
    IpPrepareQuietAt s' tick ∧ (ipLayer R MB).prepare s' tick = ok (none, s') :=
  ipPrepareQuietAt_of_prepare_none_native hEffLt (ipIcmpRingWf_of_owes hInv.owed)
    (ipPmtu6Floor_of_ipInv hInv hMtu6) (reasmSlotsConsistent_of_reasmInv hInv.reasm) hPrep

end PreparePostReuse

/-! ## Section 5: Sharp Clock-End Obstruction Counterexample -/

section Counterexample

variable {R MB : Usize}

/-- Sharpness of Obstruction A: at the clock end (`tick = core.num.U64.MAX`,
outside the public poll bound `facade.MAX_INSTANT_MS`), any otherwise idle IP
state with `want_wake = 0#u64` returns `ok (none, ip')` with
`ip'.host.want_wake = U64.max - 1`, and a second same-tick `prepare` returns
`ok (none, ip'')` with `ip''.host.want_wake = core.num.U64.MAX` (`ip'' ≠ ip'`). -/
theorem ip_prepare_idle_not_fixed_point_at_clock_end
    {ip : StackIp R MB}
    (hWant : ip.host.want_wake = 0#u64)
    (hRoutes : (ip.host.routes4_len ||| ip.host.routes6_len) = 0#usize)
    (hIdent : ip.host.ident4_wake = 0#u64)
    (hPmtu4 : ip.host.has_pmtu4 = false)
    (hPmtu6 : ip.host.has_pmtu6 = false)
    (hIcmpLen : ip.host.icmp.len = 0#usize)
    (hReasm : ip.reasm.earliest = core.num.U64.MAX)
    (hFront : icmp.Icmp.front (ipMem R MB) ip.host.icmp = ok none) :
    ∃ ip' ip'',
      (ipLayer R MB).prepare ip core.num.U64.MAX = ok (none, ip') ∧
      (ipLayer R MB).prepare ip' core.num.U64.MAX = ok (none, ip'') ∧
      ip'.host.want_wake.val = U64.max - 1 ∧
      ip''.host.want_wake = core.num.U64.MAX ∧
      ip'' ≠ ip' := by
  have hMaxVal : core.num.U64.MAX.val = U64.max := by rw [U64.max_eq]; rfl
  obtain ⟨lim, hLim, hLimV⟩ := Library.ok_of_spec
    (U64.sub_spec (x := core.num.U64.MAX) (y := 1#u64) (by rw [hMaxVal, U64.max_eq]; decide))
  have h1v : (1#u64).val = 1 := rfl
  have hLimVal : lim.val = U64.max - 1 := by rw [hLimV.1, hMaxVal, h1v]
  have hCallMax : Machines.callNow core.num.U64.MAX = lim := by
    apply UScalar.eq_of_val_eq
    rw [Machines.callNow_val, hMaxVal, hLimVal]; omega
  let ip' : StackIp R MB := { ip with host := { ip.host with want_wake := lim } }
  let ip'' : StackIp R MB := { ip with host := { ip.host with want_wake := core.num.U64.MAX } }
  have hEffGe : ¬ (if lim > ip.host.now then lim else ip.host.now) < lim := by
    split_ifs with hGt
    · exact lt_irrefl _
    · exact hGt
  have hEffLe : lim ≤ (if lim > ip.host.now then lim else ip.host.now) := by
    split_ifs with hGt
    · exact le_rfl
    · exact Nat.le_of_not_lt hGt
  have hRun1 : (ipLayer R MB).prepare ip core.num.U64.MAX = ok (none, ip') := by
    change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare
      (ipMem R MB) ip core.num.U64.MAX = ok (none, ip')
    unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare
    rw [Machines.call_time_eq, hCallMax, bind_ok]
    have hNe : (0#u64 != core.num.U64.MAX) = true := by decide
    have hEffOk : (if lim > ip.host.now then ok lim else ok ip.host.now : Result U64) =
        ok (if lim > ip.host.now then lim else ip.host.now) := by split_ifs <;> rfl
    simp only [hWant, hNe, ↓reduceIte, hEffOk, bind_ok, hLim, hEffGe,
      lift, hRoutes, bne_self_eq_false, Bool.false_eq_true, hIdent, uncurry_apply_pair]
    rw [IpLayerPmtu.path_mtu_clock_eq]
    simp only [hPmtu4, hPmtu6, Bool.or_false, Bool.false_eq_true, ↓reduceIte, bind_ok,
      hIcmpLen, bne_self_eq_false, hReasm, hFront, ip', hIdent]
  have hRun2 : (ipLayer R MB).prepare ip' core.num.U64.MAX = ok (none, ip'') := by
    change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare
      (ipMem R MB) ip' core.num.U64.MAX = ok (none, ip'')
    unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare
    rw [Machines.call_time_eq, hCallMax, bind_ok]
    have hLimNeMax : (lim != core.num.U64.MAX) = true := by
      have : lim ≠ core.num.U64.MAX := fun e => by
        have := congrArg UScalar.val e; rw [hLimVal, hMaxVal, U64.max_eq] at this; omega
      simp [this]
    have hLimNeZero : lim ≠ 0#u64 := fun e => by
      have := congrArg UScalar.val e; rw [hLimVal, U64.max_eq] at this; simp at this
    have hEffOk : (if lim > ip.host.now then ok lim else ok ip.host.now : Result U64) =
        ok (if lim > ip.host.now then lim else ip.host.now) := by split_ifs <;> rfl
    simp only [ip', hLimNeMax, ↓reduceIte, hEffOk, bind_ok, hLimNeZero, hEffLe, lift, hRoutes,
      bne_self_eq_false, Bool.false_eq_true, hIdent, uncurry_apply_pair]
    rw [IpLayerPmtu.path_mtu_clock_eq]
    simp only [hPmtu4, hPmtu6, Bool.or_false, Bool.false_eq_true, ↓reduceIte, bind_ok,
      hIcmpLen, bne_self_eq_false, hReasm, hFront, ip'', hIdent]
  refine ⟨ip', ip'', hRun1, hRun2, hLimVal, rfl, fun hEq => ?_⟩
  have hW : ip''.host.want_wake.val = ip'.host.want_wake.val :=
    congrArg (fun x => x.host.want_wake.val) hEq
  change core.num.U64.MAX.val = lim.val at hW
  rw [hMaxVal, hLimVal, U64.max_eq] at hW; omega

end Counterexample

#print axioms ip_prepare_idle_fixed_point_no_reasm_due
#print axioms ip_prepare_idle_fixed_point_empty_icmp
#print axioms ip_prepare_idle_fixed_point_native
#print axioms ipPrepareQuietAt_of_prepare_none_native
#print axioms ip_prepare_idle_fixed_point_of_poll_clock_no_reasm
#print axioms ip_prepare_idle_fixed_point_of_poll_clock
#print axioms ipPrepareQuietAt_of_poll_clock
#print axioms ipPrepareQuietAt_of_preparePost_none
#print axioms ip_prepare_idle_fixed_point_of_ipInv
#print axioms ip_prepare_idle_not_fixed_point_at_clock_end

end StackGlue.Poll
