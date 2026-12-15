import StackProofs.Top.Glue.PollEntryIpRevalidate6Static
import StackProofs.Top.Glue.PollEntryIpConfigReplay
import StackProofs.Top.Glue.PollEntryLinkConfigReplay

/-! # Unconditional `Ip.configure6` with Nonempty Static IPv6 Routes and Pending ICMP (Lane 17b)

Lifts `revalidate_owed6_static_spec` (Lane 17a) to `Ip.configure6` and `Stack.configure`:
1. Because `Ip.configure6` clears `v6_len := 0#usize` and marks all configured IPv6 entries
   unassigned before `Host.revalidate_owed6`, `revalidate_frame6_static_eq_when_no_addrs`
   implies `revalidate_frame6_static gw [] rs effectiveNow = IpLayerDropTo.revalidate_frame6 gw []`
   for EVERY installed IPv6 static-route table `rs` and configure clock `effectiveNow`.
2. Hence `apply_configure6_exact_static` / `apply_configure6_exact_unconditional`,
   `ipConfigRel_configure6_step_unconditional`, `applyIpRoutesCall_ipRoutesStep_unconditional`,
   `stack_configure_ip_preserves_ipConfigRel_unconditional`, and
   `chain_outer_stack_configure_ip_step_unconditional` hold **completely unconditionally**
   (zero `routes6_len = 0 ∨ icmp.len = 0` or `CombinedIpScope6Guard` premise) while reusing
   the exact existing `IpConfigEv.configure6` / `ipConfigRfc` reading with zero change.
3. Feeds directly into combined Link + IP schedule replay (`chain_routes_schedule_reach_all_ip_calls`
   and `stack_configure_combined_without_scope6_guard`) without editing shared `CombinedRoutes`
   files, alongside concrete witnesses for both `Ip.configure6` with nonempty `routes6` + `icmp`
   and general `Host.revalidate_owed6` with assigned `v6_len > 0` (route-order tie-breaking,
   expiration, quote-byte preservation, and strict divergence from `revalidate_frame6`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_link fictionet_layer_ip
open LinkLayerState LinkLayerTop LinkLayerNdCore LinkLayerNdBridge LinkDriven
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

local notation "WireFrame" => fictionet_interface_frames.Wire (Slice U8)
local notation "DevFrame" => fictionet_interface_frames.Device
local notation "SendRef" => fictionet_interface_datagrams.SendRefusal
local notation "IpRef" => layer.PairRefusal StackDriven.IpUp StackDriven.Unreachable

section UnconditionalConfigure6

variable {R MB : Usize}

private theorem configure6_const_eight_local : CONFIGURED6 = ok 8#usize := by
  unfold CONFIGURED6 fictionet_layer_ip.ADDRESSES
  obtain ⟨v, hv, hval⟩ := Library.ok_of_spec (Usize.mul_spec (x := 2#usize) (y := 4#usize) (by scalar_tac))
  rw [hv, ok.injEq]; exact UScalar.eq_of_val_eq (by simpa using hval)

private theorem configure6_loop_spec_local (addrs6 : Slice Cidr6) :
    ∀ (k : Nat) (six : Configured6) (idx : Usize),
      min addrs6.length 8 - idx.val = k → idx.val ≤ min addrs6.length 8 →
      six.addresses.val.take idx.val = addrs6.val.take idx.val →
      six.assigned.val.take idx.val = List.replicate idx.val false →
      six.deprecated.val.take idx.val = List.replicate idx.val false →
      ∃ six' at_,
        Ip.configure6_loop addrs6 six idx = ok (six', at_) ∧ at_.val = min addrs6.length 8 ∧
        six'.router = six.router ∧ six'.changes = six.changes ∧
        six'.addresses.val.take at_.val = addrs6.val.take at_.val ∧
        six'.assigned.val.take at_.val = List.replicate at_.val false ∧
        six'.deprecated.val.take at_.val = List.replicate at_.val false := by
  intro k; induction k with
  | zero =>
    intro six idx hk hle hA hAs hDp
    have hge : ¬ ((idx < Slice.len addrs6) && (idx < 8#usize)) = true := fun h => by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have h1 : idx.val < addrs6.length := h.1; have h2 : idx.val < 8 := h.2; omega
    refine ⟨six, idx, ?_, by omega, rfl, rfl, hA, hAs, hDp⟩
    rw [Ip.configure6_loop, configure6_const_eight_local, bind_ok]
    simp only [hge, Bool.false_eq_true, ↓reduceIte]
  | succ k ih =>
    intro six idx hk hle hA hAs hDp
    have hltA : idx.val < addrs6.length := by omega
    have hlt8 : idx.val < 8 := by omega
    obtain ⟨c, hc, hcv⟩ := Library.ok_of_spec (Slice.index_usize_spec addrs6 idx hltA)
    obtain ⟨a', ha', ha'v⟩ := Library.ok_of_spec (Array.update_spec six.addresses idx c (by scalar_tac))
    obtain ⟨as', has', has'v⟩ := Library.ok_of_spec (Array.update_spec six.assigned idx false (by scalar_tac))
    obtain ⟨dp', hdp', hdp'v⟩ := Library.ok_of_spec (Array.update_spec six.deprecated idx false (by scalar_tac))
    obtain ⟨idx1, hidx1, hidx1v⟩ := Library.ok_of_spec (Usize.add_spec (x := idx) (y := 1#usize) (by scalar_tac))
    have h1 : idx1.val = idx.val + 1 := by simpa using hidx1v
    let six1 : Configured6 := { six with addresses := a', assigned := as', deprecated := dp' }
    have hlenA : six.addresses.val.length = 8 := six.addresses.property
    have hlenAs : six.assigned.val.length = 8 := six.assigned.property
    have hlenDp : six.deprecated.val.length = 8 := six.deprecated.property
    have hA1 : six1.addresses.val.take idx1.val = addrs6.val.take idx1.val := by
      show a'.val.take idx1.val = addrs6.val.take idx1.val
      rw [h1, ha'v, Array.set_val_eq, IpLayerSix.take_set_succ _ _ _ (by omega), hA,
        List.take_succ_eq_append_getElem hltA, hcv]
    have hAs1 : six1.assigned.val.take idx1.val = List.replicate idx1.val false := by
      show as'.val.take idx1.val = List.replicate idx1.val false
      rw [h1, has'v, Array.set_val_eq, IpLayerSix.take_set_succ _ _ _ (by omega), hAs, List.replicate_succ']
    have hDp1 : six1.deprecated.val.take idx1.val = List.replicate idx1.val false := by
      show dp'.val.take idx1.val = List.replicate idx1.val false
      rw [h1, hdp'v, Array.set_val_eq, IpLayerSix.take_set_succ _ _ _ (by omega), hDp, List.replicate_succ']
    obtain ⟨six', at_, hloop, hat, hrt, hch, htake, hasF, hdpF⟩ :=
      ih six1 idx1 (by omega) (by omega) hA1 hAs1 hDp1
    refine ⟨six', at_, ?_, hat, hrt, hch, htake, hasF, hdpF⟩
    rw [Ip.configure6_loop, configure6_const_eight_local, bind_ok]
    have hcond : ((idx < Slice.len addrs6) && (idx < 8#usize)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨by show idx.val < addrs6.length; omega, by show idx.val < 8; omega⟩
    simp only [hcond, ↓reduceIte, hc, ha', has', hdp', hidx1, bind_ok]; exact hloop

private theorem hold6_loop_unassigned_local (dep : Bool) (host : StackHost R MB) (hLen : host.six.len.val ≤ 8)
    (hUnas : host.six.assigned.val.take host.six.len.val = List.replicate host.six.len.val false) :
    ∀ (k : Nat) (idx : Usize), host.six.len.val - idx.val = k → idx.val ≤ host.six.len.val →
      Host.hold6_loop (StackEffect.Tx.ipMem R MB) host dep idx =
        Host.hold6_loop (StackEffect.Tx.ipMem R MB) host dep host.six.len := by
  intro k; induction k with
  | zero => intro idx hk hle; rw [show idx = host.six.len from UScalar.eq_of_val_eq (by omega)]
  | succ k ih =>
    intro idx hk hle; have hlt : idx.val < host.six.len.val := by omega
    obtain ⟨b, hb, hbv⟩ := Library.ok_of_spec (Array.index_usize_spec host.six.assigned idx (by scalar_tac))
    obtain ⟨d, hd, _⟩ := Library.ok_of_spec (Array.index_usize_spec host.six.deprecated idx (by scalar_tac))
    obtain ⟨idx1, hidx1, hidx1v⟩ := Library.ok_of_spec (Usize.add_spec (x := idx) (y := 1#usize) (by scalar_tac))
    have h1 : idx1.val = idx.val + 1 := by simpa using hidx1v
    have hbf : b = false := by
      have hget := congrArg (fun l => l[idx.val]?) hUnas
      have hlenAs : host.six.assigned.val.length = 8 := host.six.assigned.property
      simp only [List.getElem?_take_of_lt hlt,
        List.getElem?_eq_getElem (by omega : idx.val < host.six.assigned.val.length),
        List.getElem?_replicate, hlt, ↓reduceIte, Option.some.injEq] at hget
      exact hbv.trans hget
    rw [Host.hold6_loop]
    have hcond : idx < host.six.len := hlt
    simp only [hcond, ↓reduceIte, hb, hd, hbf, Bool.false_and, Bool.false_eq_true, bind_ok, hidx1]
    exact ih idx1 (by omega) (by omega)

private theorem hold6_unassigned_local (dep : Bool) (host : StackHost R MB) (hLen : host.six.len.val ≤ 8)
    (hUnas : host.six.assigned.val.take host.six.len.val = List.replicate host.six.len.val false) :
    Host.hold6 (StackEffect.Tx.ipMem R MB) host dep = ok host := by
  unfold Host.hold6
  rw [hold6_loop_unassigned_local dep host hLen hUnas host.six.len.val 0#usize (by simp) (Nat.zero_le _),
    Host.hold6_loop]
  simp only [(by scalar_tac : ¬ (host.six.len < host.six.len)), ↓reduceIte, bind_ok]
  cases host with
  | mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ six _ _ _ _ => cases six; rfl

/-- Unconditional exact native `Ip.configure6` specification (valid even when BOTH
`ip.host.routes6_len > 0#usize` and `ip.host.icmp.len > 0#usize`): captures every
address/router, stable-field, cache-clear, change-counter, and live-bound conclusion
of `apply_configure6_exact`, together with both the generalized `revalidate_frame6_static`
FIFO in `Owes` (at `max(now, ip.host.now)`) and its exact equivalence to
`IpLayerDropTo.revalidate_frame6 (liveGateway6 ip') []`. -/
theorem apply_configure6_exact_static {floor : Nat} {ip : StackDriven.IpState R MB} (hb : IpLiveBounds ip floor)
    {fs : List StackBoundary.Frame} (howed : Owes (StackEffect.Tx.ipMem R MB) ip.host.icmp fs)
    (now : U64) (addrs6 : Slice Cidr6) (router6 : U128) :
    ∃ ip',
      applyIpRoutesCall ip (.configure6 now addrs6 router6) = ok ip' ∧
      IpConfigStable ip ip' ∧ IpLiveBounds ip' floor ∧
      ip'.host.six.len.val = min addrs6.length 8 ∧
      ip'.host.six.gateway = router6 ∧ ip'.host.six.router = ip.host.six.router ∧
      ip'.host.six.changes = core.num.U64.wrapping_add ip.host.six.changes 1#u64 ∧
      ip'.host.six.addresses.val.take ip'.host.six.len.val = addrs6.val.take ip'.host.six.len.val ∧
      ip'.host.six.assigned.val.take ip'.host.six.len.val = List.replicate ip'.host.six.len.val false ∧
      ip'.host.six.deprecated.val.take ip'.host.six.len.val = List.replicate ip'.host.six.len.val false ∧
      liveAddrs6 ip' = [] ∧ liveGateway6 ip' = IpLayerSix.gatewayOf ip'.host.six ∧
      ip'.host.last6 = (0#u128, 0#u128, none) ∧ ip'.host.last6_until = core.num.U64.MAX ∧
      liveAddrs4 ip' = liveAddrs4 ip ∧ liveGateway4 ip' = liveGateway4 ip ∧
      liveRoutes4 ip' = liveRoutes4 ip ∧ liveRoutes6 ip' = liveRoutes6 ip ∧
      Owes (StackEffect.Tx.ipMem R MB) ip'.host.icmp
        (fs.filterMap (revalidate_frame6_static (liveGateway6 ip') [] (liveRoutes6 ip')
          (core.cmp.impls.OrdU64.max now ip.host.now))) ∧
      Owes (StackEffect.Tx.ipMem R MB) ip'.host.icmp
        (fs.filterMap (IpLayerDropTo.revalidate_frame6 (liveGateway6 ip') [])) := by
  obtain ⟨six1, at_, hloop, hat, hrt, hch, htake, hasF, hdpF⟩ :=
    configure6_loop_spec_local addrs6 (min addrs6.length 8) ip.host.six 0#usize (by simp) (Nat.zero_le _)
      rfl rfl rfl
  let six2 : Configured6 := { six1 with len := at_, gateway := router6 }
  have hLen2 : six2.len.val ≤ 8 := by show at_.val ≤ 8; omega
  let h0 : StackHost R MB := { ip.host with v6_len := 0#usize, six := six2 }
  have hh0 : Host.hold6 (StackEffect.Tx.ipMem R MB) h0 false = ok h0 := hold6_unassigned_local false h0 hLen2 hasF
  have hh1 : Host.hold6 (StackEffect.Tx.ipMem R MB) h0 true = ok h0 := hold6_unassigned_local true h0 hLen2 hasF
  let gw := IpLayerSix.gatewayOf six2
  have hgw : (if h0.six.gateway != 0#u128 then ok h0.six.gateway else ok h0.six.router : Result U128) = ok gw := by
    unfold gw IpLayerSix.gatewayOf; split <;> rfl
  let hA : StackHost R MB :=
    { h0 with config := { h0.config with gateway6 := gw }, last6 := (0#u128, 0#u128, none), last6_until := core.num.U64.MAX }
  by_cases hz : ip.host.icmp.len = 0#usize
  · have hfs : fs = [] := List.eq_nil_of_length_eq_zero (by rw [howed.frames_len, hz]; rfl)
    subst hfs
    let ip' : StackDriven.IpState R MB :=
      { ip with host := { hA with six := { hA.six with changes := core.num.U64.wrapping_add six2.changes 1#u64 } } }
    have hrun : applyIpRoutesCall ip (.configure6 now addrs6 router6) = ok ip' := by
      unfold applyIpRoutesCall Ip.configure6; dsimp only; rw [hloop, bind_ok]; unfold Ip.apply6
      change (do let host ← Host.hold6 (StackEffect.Tx.ipMem R MB) h0 false; _) = ok ip'
      rw [hh0, bind_ok, hh1, bind_ok, hgw, bind_ok]
      have hz0 : (h0.icmp.len != 0#usize) = false := by change (ip.host.icmp.len != 0#usize) = false; simp [hz]
      simp only [hz0, Bool.false_eq_true, ↓reduceIte, bind_ok, lift]; rfl
    refine ⟨ip', hrun, .refl ip,
      ⟨hb.memLaws, hb.v4Len, Nat.zero_le 4, hb.routes4Len, hb.routes6Len, hLen2,
        hb.mtuGe, hb.mtuLe, hb.mtu6Ge, hb.mtu6Le, hb.icmpCountHalf⟩,
      hat, rfl, hrt, by show core.num.U64.wrapping_add six2.changes 1#u64 = _; rw [show six2.changes = ip.host.six.changes from hch],
      htake, hasF, hdpF, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, howed, howed⟩
  · obtain ⟨updated, hRev⟩ := revalidate_owed6_static_spec (StackEffect.Tx.ipMem R MB) hb.memLaws
      hA now ip.host.v6.to_slice ip.host.routes6.to_slice rfl (Nat.zero_le _) rfl fs howed hb.icmpCountHalf
    let ip' : StackDriven.IpState R MB :=
      { ip with host := { updated with six := { updated.six with changes := core.num.U64.wrapping_add six2.changes 1#u64 } } }
    have h6 : updated.six = six2 := by rw [hRev.icmp_only]
    have hrun : applyIpRoutesCall ip (.configure6 now addrs6 router6) = ok ip' := by
      unfold applyIpRoutesCall Ip.configure6; dsimp only; rw [hloop, bind_ok]; unfold Ip.apply6
      change (do let host ← Host.hold6 (StackEffect.Tx.ipMem R MB) h0 false; _) = ok ip'
      rw [hh0, bind_ok, hh1, bind_ok, hgw, bind_ok]
      have hz' : (h0.icmp.len != 0#usize) = true := by change (ip.host.icmp.len != 0#usize) = true; simpa using hz
      simp only [hz', ↓reduceIte, lift]; rw [hRev.revalidate_eq, bind_ok, h6, bind_ok]; simp only [ip', h6]
    have hu := hRev.icmp_only
    have hOwedStatic : Owes (StackEffect.Tx.ipMem R MB) ip'.host.icmp
        (fs.filterMap (revalidate_frame6_static (liveGateway6 ip') [] (liveRoutes6 ip')
          (core.cmp.impls.OrdU64.max now ip.host.now))) := by
      have hgwEq : liveGateway6 ip' = hA.config.gateway6 := by change updated.config.gateway6 = _; rw [hu]
      have hr6Eq : liveRoutes6 ip' = ip.host.routes6.to_slice.val.take hA.routes6_len.val := by
        change updated.routes6.val.take updated.routes6_len.val = ip.host.routes6.to_slice.val.take ip.host.routes6_len.val
        rw [hu, Array.val_to_slice]
      have hnowEq : core.cmp.impls.OrdU64.max now ip.host.now = core.cmp.impls.OrdU64.max now hA.now := rfl
      have hfnEq : revalidate_frame6_static (liveGateway6 ip') [] (liveRoutes6 ip')
          (core.cmp.impls.OrdU64.max now ip.host.now) =
          revalidate_frame6_static hA.config.gateway6 (ip.host.v6.to_slice.val.take hA.v6_len.val)
            (ip.host.routes6.to_slice.val.take hA.routes6_len.val) (core.cmp.impls.OrdU64.max now hA.now) := by
        rw [hgwEq, hr6Eq, hnowEq]; rfl
      rw [hfnEq]; exact hRev.owes
    have hOwedLegacy : Owes (StackEffect.Tx.ipMem R MB) ip'.host.icmp
        (fs.filterMap (IpLayerDropTo.revalidate_frame6 (liveGateway6 ip') [])) := by
      have hfeq : revalidate_frame6_static (liveGateway6 ip') [] (liveRoutes6 ip')
          (core.cmp.impls.OrdU64.max now ip.host.now) =
          IpLayerDropTo.revalidate_frame6 (liveGateway6 ip') [] := by
        funext p; exact revalidate_frame6_static_eq_when_no_addrs _ _ _ p
      rwa [hfeq] at hOwedStatic
    refine ⟨ip', hrun,
      ⟨rfl, rfl, rfl, rfl, by change updated.now = ip.host.now; rw [hu],
        by change updated.acquiring4 = ip.host.acquiring4; rw [hu]⟩,
      ⟨hb.memLaws, by show updated.v4_len.val ≤ 4; rw [hu]; exact hb.v4Len,
        by show updated.v6_len.val ≤ 4; rw [hu]; exact Nat.zero_le 4,
        by show updated.routes4_len.val ≤ 8; rw [hu]; exact hb.routes4Len,
        by show updated.routes6_len.val ≤ 8; rw [hu]; exact hb.routes6Len,
        by show updated.six.len.val ≤ 8; rw [h6]; exact hLen2,
        by show floor ≤ updated.config.mtu.val; rw [hu]; exact hb.mtuGe,
        by show updated.config.mtu.val ≤ 65535; rw [hu]; exact hb.mtuLe,
        by show floor ≤ IpLayerPmtu.hostMtu6 updated; rw [hu]; exact hb.mtu6Ge,
        by show IpLayerPmtu.hostMtu6 updated ≤ 65535; rw [hu]; exact hb.mtu6Le,
        by rw [hRev.count_eq]; exact hb.icmpCountHalf⟩,
      by show updated.six.len.val = _; rw [h6]; exact hat,
      by show updated.six.gateway = _; rw [h6],
      by show updated.six.router = _; rw [h6]; exact hrt,
      by show core.num.U64.wrapping_add six2.changes 1#u64 = _; rw [show six2.changes = ip.host.six.changes from hch],
      by show updated.six.addresses.val.take updated.six.len.val = addrs6.val.take updated.six.len.val; rw [h6]; exact htake,
      by show updated.six.assigned.val.take updated.six.len.val = List.replicate updated.six.len.val false; rw [h6]; exact hasF,
      by show updated.six.deprecated.val.take updated.six.len.val = List.replicate updated.six.len.val false; rw [h6]; exact hdpF,
      by change updated.v6.val.take updated.v6_len.val = []; rw [hu]; rfl,
      by change updated.config.gateway6 = IpLayerSix.gatewayOf { updated.six with changes := _ }; rw [hu]; rfl,
      by show updated.last6 = _; rw [hu],
      by show updated.last6_until = _; rw [hu],
      by change updated.v4.val.take updated.v4_len.val = ip.host.v4.val.take ip.host.v4_len.val; rw [hu],
      by change updated.config.gateway4 = ip.host.config.gateway4; rw [hu],
      by change updated.routes4.val.take updated.routes4_len.val = ip.host.routes4.val.take ip.host.routes4_len.val; rw [hu],
      by change updated.routes6.val.take updated.routes6_len.val = ip.host.routes6.val.take ip.host.routes6_len.val; rw [hu],
      hOwedStatic, hOwedLegacy⟩

/-- Guard-free drop-in counterpart of `apply_configure6_exact`: removes the
`ip.host.routes6_len = 0#usize ∨ ip.host.icmp.len = 0#usize` scope premise completely. -/
theorem apply_configure6_exact_unconditional {ip : StackDriven.IpState R MB} (hb : IpLiveBounds ip)
    {fs : List StackBoundary.Frame} (howed : Owes (StackEffect.Tx.ipMem R MB) ip.host.icmp fs)
    (now : U64) (addrs6 : Slice Cidr6) (router6 : U128) :
    ∃ ip',
      applyIpRoutesCall ip (.configure6 now addrs6 router6) = ok ip' ∧
      IpConfigStable ip ip' ∧ IpLiveBounds ip' ∧
      ip'.host.six.len.val = min addrs6.length 8 ∧
      ip'.host.six.gateway = router6 ∧ ip'.host.six.router = ip.host.six.router ∧
      ip'.host.six.addresses.val.take ip'.host.six.len.val = addrs6.val.take ip'.host.six.len.val ∧
      ip'.host.six.assigned.val.take ip'.host.six.len.val = List.replicate ip'.host.six.len.val false ∧
      ip'.host.six.deprecated.val.take ip'.host.six.len.val = List.replicate ip'.host.six.len.val false ∧
      liveAddrs6 ip' = [] ∧ liveGateway6 ip' = IpLayerSix.gatewayOf ip'.host.six ∧
      ip'.host.last6 = (0#u128, 0#u128, none) ∧
      liveAddrs4 ip' = liveAddrs4 ip ∧ liveGateway4 ip' = liveGateway4 ip ∧
      liveRoutes4 ip' = liveRoutes4 ip ∧ liveRoutes6 ip' = liveRoutes6 ip ∧
      Owes (StackEffect.Tx.ipMem R MB) ip'.host.icmp
        (fs.filterMap (IpLayerDropTo.revalidate_frame6 (liveGateway6 ip') [])) := by
  obtain ⟨ip', hrun, hst, hb', hlen, hgw, hrt, -, htk, has, hdp, hv6, hgw6, hl6, -, hv4, hgw4, hr4, hr6, -, how⟩ :=
    apply_configure6_exact_static hb howed now addrs6 router6
  exact ⟨ip', hrun, hst, hb', hlen, hgw, hrt, htk, has, hdp, hv6, hgw6, hl6, hv4, hgw4, hr4, hr6, how⟩

/-- Specialization check: on the existing admissible scope `routes6_len = 0 ∨ icmp.len = 0`,
`apply_configure6_exact_static` agrees identically with `apply_configure6_exact` and the
generalized static revalidation equals `IpLayerDropTo.revalidate_frame6` frame-for-frame. -/
theorem apply_configure6_specializes_admissible {ip : StackDriven.IpState R MB} (hb : IpLiveBounds ip)
    {fs : List StackBoundary.Frame} (howed : Owes (StackEffect.Tx.ipMem R MB) ip.host.icmp fs)
    (hScope : ip.host.routes6_len = 0#usize ∨ ip.host.icmp.len = 0#usize)
    (now : U64) (addrs6 : Slice Cidr6) (router6 : U128) :
    ∃ ip',
      applyIpRoutesCall ip (.configure6 now addrs6 router6) = ok ip' ∧
      fs.filterMap (revalidate_frame6_static (liveGateway6 ip') [] (liveRoutes6 ip')
        (core.cmp.impls.OrdU64.max now ip.host.now)) =
      fs.filterMap (IpLayerDropTo.revalidate_frame6 (liveGateway6 ip') []) ∧
      (∀ ipOld, applyIpRoutesCall ip (.configure6 now addrs6 router6) = ok ipOld → ipOld = ip') := by
  obtain ⟨ip', hrun, -⟩ := apply_configure6_exact hb howed hScope now addrs6 router6
  refine ⟨ip', hrun, ?_, fun ipOld hOld => Result.ok_injective (hOld.symm.trans hrun)⟩
  have hfeq : revalidate_frame6_static (liveGateway6 ip') [] (liveRoutes6 ip')
      (core.cmp.impls.OrdU64.max now ip.host.now) =
      IpLayerDropTo.revalidate_frame6 (liveGateway6 ip') [] := by
    funext p; exact revalidate_frame6_static_eq_when_no_addrs _ _ _ p
  rw [hfeq]

end UnconditionalConfigure6

section UnconditionalIpConfigRel

variable {R MB : Usize} {hosts : Whole.Hosts} {ctor : Whole.State → Prop}

/-- Unconditional `.configure6` step on `IpConfigRel`: removes `routes6_len = 0 ∨ icmp.len = 0`
completely while reusing the exact existing `IpConfigEv.configure6` / `ipConfigRfc` reading
(zero event or control-reading change required for `Ip.configure6`, verbatim `h₂`). -/
theorem ipConfigRel_configure6_step_unconditional {ip : StackDriven.IpState R MB}
    {g₂ : List IpConfigEv} {h₂ : List IpControlEv}
    (rel : IpConfigRel hosts ctor ip g₂ h₂)
    (now : U64) (addrs6 : Slice Cidr6) (router6 : U128) :
    ∃ ip',
      applyIpRoutesCall ip (.configure6 now addrs6 router6) = ok ip' ∧
      liveAddrs6 ip' = [] ∧ ip'.host.six.gateway = router6 ∧
      liveGateway6 ip' = IpLayerSix.gatewayOf ip'.host.six ∧
      liveAddrs4 ip' = liveAddrs4 ip ∧ liveGateway4 ip' = liveGateway4 ip ∧
      liveRoutes4 ip' = liveRoutes4 ip ∧ liveRoutes6 ip' = liveRoutes6 ip ∧
      IpConfigStable ip ip' ∧
      IpConfigRel hosts ctor ip'
        (g₂ ++ [.configure6 now (addrs6.val.take (min addrs6.length 8)) router6]) h₂ := by
  obtain ⟨q, liveOwed, body⟩ := rel
  obtain ⟨ip', hrun, hst, hb', -, hgw6, -, -, -, -, hv6, hlgw6, -, hv4, hgw4, hr4, hr6, how'⟩ :=
    apply_configure6_exact_unconditional body.bounds body.live_owed now addrs6 router6
  exact ⟨ip', hrun, hv6, hgw6, hlgw6, hv4, hgw4, hr4, hr6, hst,
    ⟨q, liveOwed.filterMap (IpLayerDropTo.revalidate_frame6 (liveGateway6 ip') []),
      body.step_staged (fun _ h => IpConfigEv.noConfusion h) hst hb' how'⟩⟩

/-- Literally discharges `PollEntryRoutesSpec.IpRoutesStep` across ALL 6 native
`IpRoutesCall` constructors (including `.configure6`) UNCONDITIONALLY on `IpConfigRel`
with zero `icmp.len = 0`, zero `routes6_len = 0`, and zero synthesized reports/answers. -/
theorem applyIpRoutesCall_ipRoutesStep_unconditional (hosts : Whole.Hosts) (ctor : Whole.State → Prop) :
    IpRoutesStep (applyIpRoutesCall (R := R) (MB := MB)) (fun _ => none) (IpConfigRel hosts ctor) := by
  intro ip g₂ h₂ ic rel
  cases ic with
  | clearAddrs4 =>
    obtain ⟨ip', hrun, -, -, -, -, -, -, rel'⟩ := rel.clearAddrs4_step
    exact ⟨ip', _, hrun, rel'⟩
  | add4 cidr =>
    obtain ⟨added, ip', hrun, -, -, -, -, -, -, -, rel'⟩ := rel.add4_step cidr
    exact ⟨ip', _, hrun, rel'⟩
  | setRouter4 gw4 =>
    obtain ⟨ip', hrun, -, -, -, -, -, -, rel'⟩ := rel.setRouter4_step gw4
    exact ⟨ip', _, hrun, rel'⟩
  | installRoutes routing =>
    obtain ⟨ip', hrun, -, -, -, -, -, -, -, -, rel'⟩ := rel.installRoutes_step routing
    exact ⟨ip', _, hrun, rel'⟩
  | configured =>
    obtain ⟨ip', hrun, -, -, -, -, -, -, -, -, rel'⟩ := rel.configured_step
    exact ⟨ip', _, hrun, rel'⟩
  | configure6 now addrs6 router6 =>
    obtain ⟨ip', hrun, -, -, -, -, -, -, -, -, rel'⟩ :=
      ipConfigRel_configure6_step_unconditional rel now addrs6 router6
    exact ⟨ip', _, hrun, rel'⟩

/-- Unconditional full 6-stage native IP-side replay of `Stack.configure self ... = ok (true, out)`
into `IpConfigRel` — completely eliminates `CombinedIpScope6Guard`! -/
theorem stack_configure_ip_preserves_ipConfigRel_unconditional
    {self out : Stack R MB} {addrs4 : Array Cidr4 8#usize} {addrs4_len : Usize}
    {addrs6 : Array Cidr6 8#usize} {addrs6_len : Usize} {routing : Routing}
    {g₂ : List IpConfigEv} {h₂ : List IpControlEv}
    (hcfg : Stack.configure self addrs4 addrs4_len addrs6 addrs6_len routing = ok (true, out))
    (rel : IpConfigRel hosts ctor self.ip g₂ h₂) :
    ∃ es₂,
      IpConfigRel hosts ctor out.ip (g₂ ++ es₂) h₂ ∧
      IpConfigStable self.ip out.ip ∧
      liveGateway4 out.ip = routing.gateway4 ∧
      liveRoutes4 out.ip = routing.routes4.val.take (min routing.routes4_len.val (min 8 self.ip.host.route_limits.1.val)) ∧
      liveRoutes6 out.ip = routing.routes6.val.take (min routing.routes6_len.val (min 8 self.ip.host.route_limits.2.val)) ∧
      liveAddrs6 out.ip = [] ∧
      out.ip.host.six.gateway = routing.gateway6 := by
  obtain ⟨ip1, s6Slice, es5, hConfigure6, rel5, hst5, -, hgw4_1, hr4l, hr6l, hr4t, hr6t, -, -⟩ :=
    stack_configure_ip_stages1_to_5_preserves_ipConfigRel hcfg rel
  obtain ⟨ip2, hC6, hv6_2, hgw6_2, -, -, hgw4_2, hr4_2, hr6_2, hst6, rel6⟩ :=
    ipConfigRel_configure6_step_unconditional rel5 self.last_now s6Slice routing.gateway6
  have hip2 : ip2 = out.ip := Result.ok_injective (hC6.symm.trans hConfigure6)
  subst ip2
  refine ⟨es5 ++ [.configure6 self.last_now (s6Slice.val.take (min s6Slice.length 8)) routing.gateway6],
    by simpa only [List.append_assoc] using rel6,
    hst5.trans hst6, hgw4_2.trans hgw4_1,
    by rw [hr4_2, hr4t, hr4l], by rw [hr6_2, hr6t, hr6l], hv6_2, hgw6_2⟩

/-- Unconditional nested 4-layer `ChainInv` lift for all 6 IP stages of `Stack.configure`. -/
theorem chain_outer_stack_configure_ip_step_unconditional
    {L₁ U Bl Ab'' Rq₃ Rd Rf Ur₃ Q₃ A₃ KL₁ KNet KU : Type}
    {lo : layer.Takes L₁ Bl (fictionet_interface_packets.ToIp (Slice U8)) Rf
      fictionet_interface_packets.Taken StackDriven.LinkReq Rd SendRef KL₁}
    {netTakes : layer.Takes (layer.Chain L₁ (StackDriven.IpState R MB) StackDriven.IpReq
      StackDriven.LinkReq SendRef) Bl StackDriven.IpUp Rf IpRef StackDriven.IpReq Rd SendRef KNet}
    {transTakes : layer.Takes U StackDriven.IpUp Ab'' IpRef Ur₃ Rq₃ StackDriven.IpReq SendRef KU}
    {I₁ : L₁ → List (Ev Bl (fictionet_interface_packets.ToIp (Slice U8)) StackDriven.LinkReq
      fictionet_interface_packets.Taken Rd Rf Unit Unit SendRef) → Prop}
    {upperInv : U → List (Ev StackDriven.IpUp Ab'' Rq₃ Ur₃ StackDriven.IpReq IpRef Q₃ A₃ SendRef) → Prop}
    {ci : IpControlCall → Bool} {ai : RfcFormIpReading.IpAnswer → Bool}
    {state : layer.Chain (layer.Chain L₁ (StackDriven.IpState R MB) StackDriven.IpReq
      StackDriven.LinkReq SendRef) U Rq₃ StackDriven.IpReq SendRef}
    {self out : Stack R MB} {addrs4 : Array Cidr4 8#usize} {addrs4_len : Usize}
    {addrs6 : Array Cidr6 8#usize} {addrs6_len : Usize} {routing : Routing}
    {H_outer : List (Ev Bl Ab'' Rq₃ Ur₃ Rd Rf Q₃ A₃ SendRef)}
    (hIpEq : state.lower.upper = self.ip)
    (hcfg : Stack.configure self addrs4 addrs4_len addrs6 addrs6_len routing = ok (true, out))
    (inv : ChainInv netTakes transTakes (Unlessoned ci ai (ChainInv lo (StackDriven.Prepare.ipTakes R MB)
      I₁ (fun ip h => ∃ g, IpConfigRel hosts ctor ip g h))) upperInv state H_outer) :
    ChainInv netTakes transTakes (Unlessoned ci ai (ChainInv lo (StackDriven.Prepare.ipTakes R MB)
      I₁ (fun ip h => ∃ g, IpConfigRel hosts ctor ip g h))) upperInv
      { state with lower := { state.lower with upper := out.ip } } H_outer := by
  refine chain_outer_ip_routes_step (oq := none) (fun _ h => by cases h) inv ?_
  rintro h₂ ⟨g₂, rel⟩; rw [hIpEq] at rel
  obtain ⟨es₂, rel', -⟩ := stack_configure_ip_preserves_ipConfigRel_unconditional hcfg rel
  exact ⟨g₂ ++ es₂, rel'⟩

end UnconditionalIpConfigRel

section CombinedFeed

variable {R MB : Usize} {U Ab'' Rq₃ Ur₃ Q₃ A₃ KNet KU KChain : Type}
  {c₀ : _root_.Link.Calls.Config} {hosts : Whole.Hosts} {ctor : Whole.State → Prop}
  {netTakes : layer.Takes (Network R MB) WireFrame StackDriven.IpUp DevFrame IpRef StackDriven.IpReq DevFrame SendRef KNet}
  {transTakes : layer.Takes U StackDriven.IpUp Ab'' IpRef Ur₃ Rq₃ StackDriven.IpReq SendRef KU}
  {chain : layer.Takes (layer.Chain (Network R MB) U Rq₃ StackDriven.IpReq SendRef)
    WireFrame Ab'' DevFrame Ur₃ Rq₃ DevFrame SendRef KChain}
  {baseApi : Api (layer.Chain (Network R MB) U Rq₃ StackDriven.IpReq SendRef) Q₃ A₃}
  {lowerApi : Api (Network R MB) IpControlCall RfcFormIpReading.IpAnswer} {upperApi : Api U Q₃ A₃}
  {upperInv : U → List (Ev StackDriven.IpUp Ab'' Rq₃ Ur₃ StackDriven.IpReq IpRef Q₃ A₃ SendRef) → Prop}
  {ci : IpControlCall → Bool} {ai : RfcFormIpReading.IpAnswer → Bool}
  {lowerBound upperBound chainBound : Nat}
  {back : DevFrame → WireFrame → Prop} {backMid : IpRef → StackDriven.IpUp → Prop} {backUp : Ur₃ → Ab'' → Prop}
  {sizedMid : StackDriven.IpReq → Nat → Prop} {sizedUp : Rq₃ → Nat → Prop} {sizedDown : DevFrame → Nat → Prop}
  {lowerInside : Network R MB → U64 → Prop} {upperInside : U → U64 → Prop} {upperArrival : StackDriven.IpUp → Prop}
  {chainInside : layer.Chain (Network R MB) U Rq₃ StackDriven.IpReq SendRef → U64 → Prop}

local notation "NetInvAll" => Unlessoned ci ai
  (ChainInv StackDriven.Prepare.linkTakes (StackDriven.Prepare.ipTakes R MB)
    (fun l h => ∃ g, LinkConfigRel c₀ l g h) (fun ip h => ∃ g, IpConfigRel hosts ctor ip g h))
local notation "OuterInvAll" => ChainInv netTakes transTakes NetInvAll upperInv

/-- Feeds directly into `PollEntryRoutesSpec.chain_routes_schedule_reach` with
`applyDirectLinkConfig` and raw `applyIpRoutesCall` (all 6 IP calls, including `.configure6`)
over pure `LinkConfigRel c₀` and pure `IpConfigRel hosts ctor` — zero `IpCombinedGuard`! -/
theorem chain_routes_schedule_reach_all_ip_calls
    (lowerLaws : Lawful netTakes lowerApi lowerBound back backMid NetInvAll sizedMid sizedDown (fun _ => True) lowerInside)
    (upperLaws : Lawful transTakes upperApi upperBound backMid backUp upperInv sizedUp sizedMid (fun _ => True) upperInside upperArrival)
    (res : JoinResolution netTakes transTakes NetInvAll upperInv (fun _ => True))
    (chainLaws : Lawful chain baseApi chainBound back backUp OuterInvAll sizedUp sizedDown (fun _ => True) chainInside)
    (answers : Answers chain backUp OuterInvAll)
    {initial final : layer.Chain (Network R MB) U Rq₃ StackDriven.IpReq SendRef}
    (run : Reach chain (chainRoutesApiOf applyDirectLinkConfig (applyIpRoutesCall (R := R) (MB := MB))
        (chainScheduleApi netTakes transTakes.LayerInst baseApi)) backUp initial sizedUp final)
    {history : List (Ev WireFrame Ab'' Rq₃ Ur₃ DevFrame DevFrame Q₃ A₃ SendRef)}
    (start : OuterInvAll initial history) :
    ∃ nextHistory hU g₁ h₁ g₂ h₂, OuterInvAll final nextHistory ∧
      LinkConfigRel c₀ final.lower.lower g₁ h₁ ∧ IpConfigRel hosts ctor final.lower.upper g₂ h₂ ∧
      upperInv final.upper hU := by
  have stepLink : ∀ link h₁ dc, (∃ g, LinkConfigRel c₀ link g h₁) →
      ∃ link', applyDirectLinkConfig link dc = ok link' ∧ ∃ g', LinkConfigRel c₀ link' g' h₁ := by
    rintro link h₁ dc ⟨g₁, rel₁⟩
    obtain ⟨link', es₁, hrun, rel₁'⟩ := directLinkConfig_linkRoutesStep c₀ link g₁ h₁ dc rel₁
    exact ⟨link', hrun, g₁ ++ es₁, rel₁'⟩
  have stepIp : ∀ (ip : StackDriven.IpState R MB) h₂ ic, (∃ g, IpConfigRel hosts ctor ip g h₂) →
      ∃ ip', applyIpRoutesCall ip ic = ok ip' ∧
        ∃ g', IpConfigRel hosts ctor ip' g' (appendOptCall h₂ ((fun _ => none) ic)) := by
    rintro ip h₂ ic ⟨g₂, rel₂⟩
    obtain ⟨ip', es₂, hrun, rel₂'⟩ := applyIpRoutesCall_ipRoutesStep_unconditional hosts ctor ip g₂ h₂ ic rel₂
    exact ⟨ip', hrun, g₂ ++ es₂, rel₂'⟩
  obtain ⟨nextHistory, invFinal⟩ := chain_routes_schedule_reach lowerLaws upperLaws res chainLaws
    answers (fun _ _ h => by cases h) stepLink stepIp run start
  have ⟨_, hU, ⟨_, ⟨h₁, h₂, ⟨g₁, rel₁⟩, ⟨g₂, rel₂⟩, _⟩, _⟩, iU, _⟩ := invFinal
  exact ⟨nextHistory, hU, g₁, h₁, g₂, h₂, invFinal, rel₁, rel₂, iU⟩

/-- Joint Link + IP `Stack.configure` replay under ONLY the Link clock guard
(`addrs6Len = 0#usize ∨ self.last_now = self.link.now`), showing how Lane 17 completely
eliminates `CombinedIpScope6Guard` in combined route replay without touching `CombinedRoutes`. -/
theorem stack_configure_combined_without_scope6_guard
    {c₀ : _root_.Link.Calls.Config} {hosts : Whole.Hosts} {ctor : Whole.State → Prop}
    {self out : Stack R MB} {addrs4 : Array Cidr4 8#usize} {addrs4Len : Usize}
    {addrs6 : Array Cidr6 8#usize} {addrs6Len : Usize} {routing : Routing}
    {g₁ : List LinkConfigEv} {h₁ : LinkCrossed} {g₂ : List IpConfigEv} {h₂ : List IpControlEv}
    (hcfg : Stack.configure self addrs4 addrs4Len addrs6 addrs6Len routing = ok (true, out))
    (hLinkClock : addrs6Len = 0#usize ∨ self.last_now = self.link.now)
    (hLinkRel : LinkConfigRel c₀ self.link g₁ h₁)
    (hIpRel : IpConfigRel hosts ctor self.ip g₂ h₂) :
    ∃ es₁ es₂,
      LinkConfigRel c₀ out.link (g₁ ++ es₁) h₁ ∧
      IpConfigRel hosts ctor out.ip (g₂ ++ es₂) h₂ ∧
      LinkConfigStable self.link out.link ∧ IpConfigStable self.ip out.ip ∧
      out.turn = self.turn ∧ out.last_now = self.last_now ∧
      liveGateway4 out.ip = routing.gateway4 ∧
      liveRoutes4 out.ip = routing.routes4.val.take (min routing.routes4_len.val (min 8 self.ip.host.route_limits.1.val)) ∧
      liveRoutes6 out.ip = routing.routes6.val.take (min routing.routes6_len.val (min 8 self.ip.host.route_limits.2.val)) ∧
      liveAddrs6 out.ip = [] ∧ out.ip.host.six.gateway = routing.gateway6 ∧
      (∃ cs', LinkConfigRelBody c₀ out.link (g₁ ++ es₁) h₁ cs' ∧
        cs'.state.nd.owedUp = (linkPendingReports out.link).map readOwedUp) ∧
      (∃ liveOwed', Owes (StackEffect.Tx.ipMem R MB) out.ip.host.icmp liveOwed') := by
  obtain ⟨-, hLinkStable, hIpStable, hTurn, hLastNow⟩ := stack_configure_factor hcfg
  obtain ⟨es₁, hLinkRel', -, -⟩ := stack_configure_link_preserves_linkConfigRel hcfg hLinkClock hLinkRel
  obtain ⟨es₂, hIpRel', -, hGw4, hR4, hR6, hV6, hGw6⟩ :=
    stack_configure_ip_preserves_ipConfigRel_unconditional hcfg hIpRel
  obtain ⟨_, liveOwed', body'⟩ := hIpRel'
  exact ⟨es₁, es₂, hLinkRel', ⟨_, liveOwed', body'⟩, hLinkStable, hIpStable, hTurn, hLastNow,
    hGw4, hR4, hR6, hV6, hGw6, linkConfigRel_pending_reports_agree hLinkRel', ⟨liveOwed', body'.live_owed⟩⟩

end CombinedFeed

section ConcreteWitnesses

variable {R MB : Usize}

/-- Concrete IPv4 owed frame (`nextHop.length = 4`), preserved verbatim by `revalidate_owed6`. -/
def v4OwedFrame : StackBoundary.Frame :=
  ⟨natBytes 4 0x0a000001, [0x45, 0, 0, 28, 0, 0, 0, 0, 64, 1, 0, 0, 10, 0, 0, 2, 10, 0, 0, 1, 1, 2, 3, 4], 0⟩

/-- Concrete unspecified-source MLDv2 frame (`0:: -> ff02::16`) with 4 quote bytes `[0xde, 0xad, 0xbe, 0xef]`. -/
def mldV2UnspecFrame : StackBoundary.Frame :=
  ⟨natBytes 16 338963523518870617245727861364146307094,
    [0x60, 0, 0, 0, 0, 4, 58, 1] ++ natBytes 16 0 ++
      natBytes 16 338963523518870617245727861364146307094 ++ [0xde, 0xad, 0xbe, 0xef], 0⟩

def v6UnicastSrc : U128 := 0x20010db8000000000000000000000001#u128
def v6UnicastDst : U128 := 0x20010db8000100000000000000000009#u128

/-- Concrete unicast IPv6 owed frame (`2001:db8::1 -> 2001:db8:1::9`) with quote bytes `[0xca, 0xfe, 0xba, 0xbe]`. -/
def v6UnicastFrame : StackBoundary.Frame :=
  ⟨natBytes 16 0xfe800000000000000000000000000001,
    [0x60, 0, 0, 0, 0, 4, 58, 64] ++ natBytes 16 v6UnicastSrc.val ++
      natBytes 16 v6UnicastDst.val ++ [0xca, 0xfe, 0xba, 0xbe], 0⟩

def v6StaticRouteA : routes.Route6 :=
  ⟨0x20010db8000100000000000000000000#u128, 48#u8, 0xfe8000000000000000000000000000aa#u128, 100#u64⟩

def v6StaticRouteB : routes.Route6 :=
  ⟨0x20010db8000100000000000000000000#u128, 48#u8, 0xfe8000000000000000000000000000bb#u128, 200#u64⟩

private theorem mld_frame_revalidate_eq (gw : U128) :
    IpLayerDropTo.revalidate_frame6 gw [] mldV2UnspecFrame = some mldV2UnspecFrame := by
  have hmld : mld.ALL_MLDV2_ROUTERS = 338963523518870617245727861364146307094#u128 := by
    unfold mld.ALL_MLDV2_ROUTERS; rfl
  have hlen4 : mldV2UnspecFrame.nextHop.length ≠ 4 := by decide
  have hv6 : 40 ≤ mldV2UnspecFrame.bytes.length ∧ v6Version mldV2UnspecFrame.bytes = 6 := by decide
  have hsrc : (⟨BitVec.ofNat 128 (v6Src mldV2UnspecFrame.bytes)⟩ : U128) = 0#u128 := by decide
  have hdst : (⟨BitVec.ofNat 128 (v6Dst mldV2UnspecFrame.bytes)⟩ : U128) = mld.ALL_MLDV2_ROUTERS := by
    rw [hmld]; decide
  have hhop : hop6Of gw [] mld.ALL_MLDV2_ROUTERS = some mld.ALL_MLDV2_ROUTERS := by
    unfold hop6Of; rw [hmld]; simp only [show (338963523518870617245727861364146307094#u128).val / 2 ^ 120 = 255 by decide,
      true_or, ↓reduceIte]
  unfold IpLayerDropTo.revalidate_frame6
  simp only [hlen4, ↓reduceIte, hv6, hsrc, hdst, true_and, true_or]
  rw [hhop, Option.map_some, hmld]; rfl

private theorem unicast_frame_no_addrs_dropped (gw : U128) :
    IpLayerDropTo.revalidate_frame6 gw [] v6UnicastFrame = none := by
  have hlen4 : v6UnicastFrame.nextHop.length ≠ 4 := by decide
  have hv6 : 40 ≤ v6UnicastFrame.bytes.length ∧ v6Version v6UnicastFrame.bytes = 6 := by decide
  have hsrc : (⟨BitVec.ofNat 128 (v6Src v6UnicastFrame.bytes)⟩ : U128) ≠ 0#u128 := by decide
  unfold IpLayerDropTo.revalidate_frame6
  simp only [hlen4, ↓reduceIte, hv6, hsrc, false_and, List.any_nil, Bool.false_eq_true, or_self, and_self]

/-- Concrete native `Ip.configure6` witness OUTSIDE the old admissible scope:
BOTH `ip.host.routes6_len = 1#usize` (nonempty IPv6 static-route table) AND
`ip.host.icmp.len = 3#usize` (nonempty pending ICMP FIFO `[v4OwedFrame, mldV2UnspecFrame,
v6UnicastFrame]`). Proves `Ip.configure6` succeeds, preserves `v4OwedFrame` verbatim,
retains `mldV2UnspecFrame` with exact quote bytes, drops `v6UnicastFrame`, clears `last6`,
and keeps `liveRoutes6` intact. -/
theorem ip_configure6_nonempty_routes6_and_icmp_witness
    {ip : StackDriven.IpState R MB} (hb : IpLiveBounds ip)
    (hr6Nonempty : ip.host.routes6_len = 1#usize)
    (howed : Owes (StackEffect.Tx.ipMem R MB) ip.host.icmp [v4OwedFrame, mldV2UnspecFrame, v6UnicastFrame])
    (now : U64) (addrs6 : Slice Cidr6) (router6 : U128) :
    ip.host.routes6_len ≠ 0#usize ∧ ip.host.icmp.len ≠ 0#usize ∧
    ∃ ip',
      applyIpRoutesCall ip (.configure6 now addrs6 router6) = ok ip' ∧
      IpConfigStable ip ip' ∧
      liveRoutes6 ip' = liveRoutes6 ip ∧
      liveAddrs6 ip' = [] ∧ ip'.host.last6 = (0#u128, 0#u128, none) ∧
      Owes (StackEffect.Tx.ipMem R MB) ip'.host.icmp [v4OwedFrame, mldV2UnspecFrame] := by
  have hr6Ne : ip.host.routes6_len ≠ 0#usize := by rw [hr6Nonempty]; decide
  have hicmpNe : ip.host.icmp.len ≠ 0#usize := by
    intro hz; have hlen := howed.frames_len; rw [hz] at hlen; simp at hlen
  obtain ⟨ip', hrun, hst, -, -, -, -, -, -, -, -, hv6, -, hl6, -, -, -, -, hr6Eq, -, how'⟩ :=
    apply_configure6_exact_static hb howed now addrs6 router6
  have hv4Eq : IpLayerDropTo.revalidate_frame6 (liveGateway6 ip') [] v4OwedFrame = some v4OwedFrame := by
    unfold IpLayerDropTo.revalidate_frame6; simp only [show v4OwedFrame.nextHop.length = 4 by decide, ↓reduceIte]
  have hfilt : [v4OwedFrame, mldV2UnspecFrame, v6UnicastFrame].filterMap
      (IpLayerDropTo.revalidate_frame6 (liveGateway6 ip') []) = [v4OwedFrame, mldV2UnspecFrame] := by
    simp only [List.filterMap_cons, List.filterMap_nil, hv4Eq, mld_frame_revalidate_eq,
      unicast_frame_no_addrs_dropped]
  rw [hfilt] at how'
  exact ⟨hr6Ne, hicmpNe, ip', hrun, hst, hr6Eq, hv6, hl6, how'⟩

/-- Concrete native `Host.revalidate_owed6` witness with assigned IPv6 address (`v6_len = 1`)
and two overlapping `/48` static IPv6 routes (`routes6_len = 2`, `v6StaticRouteA` expiring at
100 before `v6StaticRouteB` expiring at 200): demonstrates (1) first-in-table tie-breaking at
`effectiveNow = 50` rewriting `v6UnicastFrame` to `v6StaticRouteA.gateway` with exact quote
bytes preserved, (2) expiration fallback to `v6StaticRouteB.gateway` at `effectiveNow = 150`,
(3) drop when both expire at `effectiveNow = 250` with `gateway6 = 0`, and (4) strict
divergence from `IpLayerDropTo.revalidate_frame6` (which ignores static routes and drops the
unicast frame). -/
theorem revalidate_owed6_assigned_v6_static_route_divergence_witness
    {host : StackHost R MB} (hLaws : MemLaws (StackEffect.Tx.ipMem R MB))
    (hGw0 : host.config.gateway6 = 0#u128)
    (hNow : host.now.val ≤ 50)
    (hV6 : host.v6.val.take host.v6_len.val = [⟨v6UnicastSrc, 64#u8⟩])
    (hV6Len : host.v6_len.val ≤ 4)
    (hR6 : host.routes6.val.take host.routes6_len.val = [v6StaticRouteA, v6StaticRouteB])
    (howed : Owes (StackEffect.Tx.ipMem R MB) host.icmp [v4OwedFrame, v6UnicastFrame])
    (hHalf : host.icmp.count.val + host.icmp.count.val ≤ Usize.max) :
    let addrs : List Cidr6 := [⟨v6UnicastSrc, 64#u8⟩]
    let rs : List routes.Route6 := [v6StaticRouteA, v6StaticRouteB]
    let rewrittenA : StackBoundary.Frame := { v6UnicastFrame with nextHop := natBytes 16 v6StaticRouteA.gateway.val }
    let rewrittenB : StackBoundary.Frame := { v6UnicastFrame with nextHop := natBytes 16 v6StaticRouteB.gateway.val }
    revalidate_frame6_static 0#u128 addrs rs 50#u64 v6UnicastFrame = some rewrittenA ∧
    revalidate_frame6_static 0#u128 addrs rs 150#u64 v6UnicastFrame = some rewrittenB ∧
    revalidate_frame6_static 0#u128 addrs rs 250#u64 v6UnicastFrame = none ∧
    IpLayerDropTo.revalidate_frame6 0#u128 addrs v6UnicastFrame = none ∧
    rewrittenA.bytes = v6UnicastFrame.bytes ∧
    ∃ updated,
      Host.revalidate_owed6 (StackEffect.Tx.ipMem R MB) host 50#u64 = ok updated ∧
      updated = { host with icmp := updated.icmp } ∧
      Owes (StackEffect.Tx.ipMem R MB) updated.icmp [v4OwedFrame, rewrittenA] := by
  intro addrs rs rewrittenA rewrittenB
  have hlen4 : v6UnicastFrame.nextHop.length ≠ 4 := by decide
  have hv6 : 40 ≤ v6UnicastFrame.bytes.length ∧ v6Version v6UnicastFrame.bytes = 6 := by decide
  have hsrc : (⟨BitVec.ofNat 128 (v6Src v6UnicastFrame.bytes)⟩ : U128) = v6UnicastSrc := by decide
  have hdst : (⟨BitVec.ofNat 128 (v6Dst v6UnicastFrame.bytes)⟩ : U128) = v6UnicastDst := by decide
  have hheld : addrs.any (fun a => decide (a.address = v6UnicastSrc)) = true := by decide
  have hsel50 : selectRoute6 rs v6UnicastDst 50#u64 = some v6StaticRouteA.gateway :=
    selectRoute6_tie_first_wins v6StaticRouteA v6StaticRouteB v6UnicastDst 50#u64
      (by decide) (by decide) (by decide)
  have hsel150 : selectRoute6 rs v6UnicastDst 150#u64 = some v6StaticRouteB.gateway := by
    rw [show rs = v6StaticRouteA :: [v6StaticRouteB] from rfl,
      selectRoute6_expired_cons v6StaticRouteA [v6StaticRouteB] v6UnicastDst 150#u64 (by decide)]
    unfold selectRoute6 selectRoute6Step route6MatchesAt; decide
  have hsel250 : selectRoute6 rs v6UnicastDst 250#u64 = none := by
    rw [show rs = v6StaticRouteA :: [v6StaticRouteB] from rfl,
      selectRoute6_expired_cons v6StaticRouteA [v6StaticRouteB] v6UnicastDst 250#u64 (by decide),
      selectRoute6_expired_cons v6StaticRouteB [] v6UnicastDst 250#u64 (by decide), selectRoute6_nil]
  have hhopA : hop6Of v6StaticRouteA.gateway addrs v6UnicastDst = some v6StaticRouteA.gateway := by decide
  have hhopB : hop6Of v6StaticRouteB.gateway addrs v6UnicastDst = some v6StaticRouteB.gateway := by decide
  have hhop0 : hop6Of 0#u128 addrs v6UnicastDst = none := by decide
  have h50 : revalidate_frame6_static 0#u128 addrs rs 50#u64 v6UnicastFrame = some rewrittenA := by
    unfold revalidate_frame6_static
    simp only [hlen4, ↓reduceIte, hv6, hsrc, hdst, hheld, or_true, hsel50, Option.getD_some, hhopA, Option.map_some]
    rfl
  have h150 : revalidate_frame6_static 0#u128 addrs rs 150#u64 v6UnicastFrame = some rewrittenB := by
    unfold revalidate_frame6_static
    simp only [hlen4, ↓reduceIte, hv6, hsrc, hdst, hheld, or_true, hsel150, Option.getD_some, hhopB, Option.map_some]
    rfl
  have h250 : revalidate_frame6_static 0#u128 addrs rs 250#u64 v6UnicastFrame = none := by
    unfold revalidate_frame6_static
    simp only [hlen4, ↓reduceIte, hv6, hsrc, hdst, hheld, or_true, hsel250, Option.getD_none, hhop0, Option.map_none, and_self]
  have hOld : IpLayerDropTo.revalidate_frame6 0#u128 addrs v6UnicastFrame = none := by
    unfold IpLayerDropTo.revalidate_frame6
    simp only [hlen4, ↓reduceIte, hv6, hsrc, hdst, hheld, or_true, hhop0, Option.map_none, and_self]
  obtain ⟨updated, hRev⟩ := revalidate_owed6_static_spec (StackEffect.Tx.ipMem R MB) hLaws
    host 50#u64 host.v6.to_slice host.routes6.to_slice rfl (by simpa [Array.to_slice, Slice.length] using hV6Len)
    rfl [v4OwedFrame, v6UnicastFrame] howed hHalf
  have hMax50 : core.cmp.impls.OrdU64.max 50#u64 host.now = 50#u64 := by
    unfold core.cmp.impls.OrdU64.max; split_ifs with h
    · rfl
    · apply UScalar.eq_of_val_eq
      have h50v : (50#u64).val = 50 := rfl
      have : ¬ (host.now.val < (50#u64).val) := h; omega
  have hOw' : Owes (StackEffect.Tx.ipMem R MB) updated.icmp
      ([v4OwedFrame, v6UnicastFrame].filterMap (revalidate_frame6_static 0#u128 addrs rs 50#u64)) := by
    simpa only [hGw0, Array.val_to_slice, hV6, hR6, hMax50] using hRev.owes
  have hv4Eq : revalidate_frame6_static 0#u128 addrs rs 50#u64 v4OwedFrame = some v4OwedFrame :=
    revalidate_frame6_static_ipv4 0#u128 addrs rs 50#u64 v4OwedFrame (by decide)
  rw [List.filterMap_cons, hv4Eq, List.filterMap_cons, h50, List.filterMap_nil] at hOw'
  exact ⟨h50, h150, h250, hOld, rfl, updated, hRev.revalidate_eq, hRev.icmp_only, hOw'⟩

end ConcreteWitnesses

#print axioms apply_configure6_exact_static
#print axioms apply_configure6_exact_unconditional
#print axioms apply_configure6_specializes_admissible
#print axioms ipConfigRel_configure6_step_unconditional
#print axioms applyIpRoutesCall_ipRoutesStep_unconditional
#print axioms stack_configure_ip_preserves_ipConfigRel_unconditional
#print axioms chain_outer_stack_configure_ip_step_unconditional
#print axioms chain_routes_schedule_reach_all_ip_calls
#print axioms stack_configure_combined_without_scope6_guard
#print axioms ip_configure6_nonempty_routes6_and_icmp_witness
#print axioms revalidate_owed6_assigned_v6_static_route_divergence_witness

end StackGlue.Poll
