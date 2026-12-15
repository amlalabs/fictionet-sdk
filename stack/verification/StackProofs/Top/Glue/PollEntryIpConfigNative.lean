import StackProofs.Top.Glue.PollIpPayloadLimits
import StackProofs.Top.Glue.PollEntryRoutesSpec
import StackProofs.Effect.Stack.InstallRoutes
import IpLayer.Lemmas.Host.StaticRouteSelection
import IpLayer.Lemmas.Host.HostJoinGroup6
import IpLayer.Effect.Apply6
import IpLayer.Step.Send

/-! Pure native whole-call characterizations of all 6 IP-layer configuration
operations in `applyIpRoutesCall` (`PollEntryRoutesSpec.lean`), effective
IPv4/IPv6 lookup readbacks (tracking replaced IPv4 addresses, replaced default
routers, and nonempty installed static routes), and the concrete IPv4 address /
default-router replacement + nonempty installed route witness.

Note on pending IP reports: `Ip.pull` natively returns `.Nothing` on every
state (`IpLayerSend.pull_spec`); actual pending IP-to-transport failure reports
live in `ip.failed_v6` (replayed by `take_failed_v6`), pending outbound ICMP
replies live in `ip.host.icmp` (`Owes`, replayed by `prepare`/`emit`), and
in-flight reassemblies live in `ip.reasm`. All three are explicitly preserved
(or revalidated via `revalidate_frame6` on `configure6`), never discarded. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace StackGlue.Poll

section LiveAccessors

variable {R MB : Usize}

def liveAddrs4 (ip : StackDriven.IpState R MB) : List Cidr4 := ip.host.v4.val.take ip.host.v4_len.val
def liveGateway4 (ip : StackDriven.IpState R MB) : U32 := ip.host.config.gateway4
def liveRoutes4 (ip : StackDriven.IpState R MB) : List routes.Route4 := ip.host.routes4.val.take ip.host.routes4_len.val
def liveRoutes6 (ip : StackDriven.IpState R MB) : List routes.Route6 := ip.host.routes6.val.take ip.host.routes6_len.val
def liveAddrs6 (ip : StackDriven.IpState R MB) : List Cidr6 := ip.host.v6.val.take ip.host.v6_len.val
def liveGateway6 (ip : StackDriven.IpState R MB) : U128 := ip.host.config.gateway6

/-- Structural bounds needed for all native IP configuration calls and lookup
readbacks (carried across both settled and staged states). -/
structure IpLiveBounds (ip : StackDriven.IpState R MB) (floor : Nat := 576) : Prop where
  memLaws : MemLaws (StackEffect.Tx.ipMem R MB)
  v4Len : ip.host.v4_len.val ≤ 4
  v6Len : ip.host.v6_len.val ≤ 4
  routes4Len : ip.host.routes4_len.val ≤ 8
  routes6Len : ip.host.routes6_len.val ≤ 8
  sixLen : ip.host.six.len.val ≤ 8
  mtuGe : floor ≤ ip.host.config.mtu.val
  mtuLe : ip.host.config.mtu.val ≤ 65535
  mtu6Ge : floor ≤ IpLayerPmtu.hostMtu6 ip.host
  mtu6Le : IpLayerPmtu.hostMtu6 ip.host ≤ 65535
  icmpCountHalf : ip.host.icmp.count.val + ip.host.icmp.count.val ≤ Usize.max

theorem IpLiveBounds.of_ipInv {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {g4 : List U32} {g6 : List U128} {ip : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpInv (StackEffect.Tx.ipMem R MB) c e4 e6 g4 g6 ip q) : IpLiveBounds ip := by
  have hv4 : ip.host.v4_len.val ≤ 4 := by
    obtain ⟨s4, hs4, hle, _⟩ := hinv.addr4
    have hEq : s4 = ip.host.v4.to_slice := Result.ok_injective hs4.symm
    subst hEq; simpa [Array.to_slice, Slice.length] using hle
  have hv6 : ip.host.v6_len.val ≤ 4 := by
    obtain ⟨s6, hs6, hle, _⟩ := hinv.addr6
    have hEq : s6 = ip.host.v6.to_slice := Result.ok_injective hs6.symm
    subst hEq; simpa [Array.to_slice, Slice.length] using hle
  have hMtuLo : 576 ≤ ip.host.config.mtu.val := by rw [hinv.cfgEq]; have := hinv.cfgOk.mtu_ge; split at this <;> omega
  have hMtuHi : ip.host.config.mtu.val ≤ 65535 := by rw [hinv.cfgEq]; exact hinv.cfgOk.mtu_le
  have hMtu6Lo : 576 ≤ IpLayerPmtu.hostMtu6 ip.host := by rw [← hinv.pmax.mtu6_eq]; have := hinv.pmax.mtu6_floor; rw [hinv.cfgEq] at hMtuLo; omega
  have hMtu6Hi : IpLayerPmtu.hostMtu6 ip.host ≤ 65535 := by rw [← hinv.pmax.mtu6_eq]; have := hinv.pmax.mtu6_le; rw [hinv.cfgEq] at hMtuHi; omega
  exact ⟨hinv.memLaws, hv4, hv6, by rw [hinv.routes4Empty]; decide, by rw [hinv.routes6Empty]; decide,
    hinv.sixLen, hMtuLo, hMtuHi, hMtu6Lo, hMtu6Hi, hinv.icmpCountHalf⟩

theorem ip_next_hop4_live_lookup {ip : StackDriven.IpState R MB} (hb : IpLiveBounds ip) (src dst : U32) (tos : U8) (now : U64) :
    ∃ staticGateway : Option U32,
      LongestPrefixRoute4 ((liveRoutes4 ip).map fun r => ⟨r.«prefix».bv, r.prefix_len.val, r.gateway.bv, r.expires_at.val⟩)
        dst.bv now.val (staticGateway.map UScalar.bv) ∧
      Host.next_hop4_for_at (StackEffect.Tx.ipMem R MB) ip.host src dst tos now =
        ok (hop4WithStatic ip.host.config (liveAddrs4 ip) (redirOf ip.host) staticGateway src dst tos) := by
  obtain ⟨sg, hlpm, hspec⟩ := next_hop4_for_at_static_spec (StackEffect.Tx.ipMem R MB) ip.host
    ip.host.v4.to_slice ip.host.routes4.to_slice rfl (by simpa [Array.to_slice, Slice.length] using hb.v4Len) rfl src dst tos now
  obtain ⟨res, hrun, heq⟩ := Library.ok_of_spec hspec
  refine ⟨sg, by simpa only [Array.val_to_slice, liveRoutes4] using hlpm, ?_⟩
  rw [hrun, heq]; simp only [Array.val_to_slice, liveAddrs4]

theorem ip_next_hop6_live_lookup {ip : StackDriven.IpState R MB} (hb : IpLiveBounds ip) (dst : U128) (now : U64) :
    ∃ staticGateway : Option U128,
      LongestPrefixRoute6 ((liveRoutes6 ip).map fun r => ⟨r.«prefix».bv, r.prefix_len.val, r.gateway.bv, r.expires_at.val⟩)
        dst.bv now.val (staticGateway.map UScalar.bv) ∧
      Host.next_hop6_at (StackEffect.Tx.ipMem R MB) ip.host dst now =
        ok ((hop6Of (staticGateway.getD (liveGateway6 ip)) (liveAddrs6 ip) dst).map
          (fun gateway => .V6 (core.num.U128.to_be_bytes gateway))) := by
  obtain ⟨sg, hlpm, hspec⟩ := next_hop6_at_static_spec (StackEffect.Tx.ipMem R MB) ip.host
    ip.host.v6.to_slice ip.host.routes6.to_slice rfl (by simpa [Array.to_slice, Slice.length] using hb.v6Len) rfl dst now
  obtain ⟨res, hrun, heq⟩ := Library.ok_of_spec hspec
  refine ⟨sg, by simpa only [Array.val_to_slice, liveRoutes6] using hlpm, ?_⟩
  rw [hrun, heq]; simp only [Array.val_to_slice, liveAddrs6, liveGateway6]

end LiveAccessors

/-! ## Exact Native Frames for All 6 `applyIpRoutesCall` Operations -/

section NativeFrames

variable {R MB : Usize}

/-- 1. `.clearAddrs4` zeroes `v4_len` (`liveAddrs4 = []`) and frames every other field. -/
theorem apply_clearAddrs4_exact {floor : Nat} {ip : StackDriven.IpState R MB} (hb : IpLiveBounds ip floor) :
    let ip' : StackDriven.IpState R MB := { ip with host := { ip.host with v4_len := 0#usize } }
    applyIpRoutesCall ip .clearAddrs4 = ok ip' ∧
    liveAddrs4 ip' = [] ∧ liveGateway4 ip' = liveGateway4 ip ∧
    liveRoutes4 ip' = liveRoutes4 ip ∧ liveRoutes6 ip' = liveRoutes6 ip ∧
    liveAddrs6 ip' = liveAddrs6 ip ∧ liveGateway6 ip' = liveGateway6 ip ∧
    ip'.host.icmp = ip.host.icmp ∧ IpConfigStable ip ip' ∧ IpLiveBounds ip' floor :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, .refl ip,
    ⟨hb.memLaws, Nat.zero_le 4, hb.v6Len, hb.routes4Len, hb.routes6Len, hb.sixLen,
      hb.mtuGe, hb.mtuLe, hb.mtu6Ge, hb.mtu6Le, hb.icmpCountHalf⟩⟩

/-- 2. `.add4 cidr` validates and appends `cidr` to `liveAddrs4` when room and
`Ip.addrs_valid` permit; otherwise leaves `liveAddrs4` unchanged; always frames
`IpConfigStable`, `host.icmp`, routes, gateways, IPv6, redirects, and PMTU. -/
theorem apply_add4_exact {floor : Nat} {ip : StackDriven.IpState R MB} (hb : IpLiveBounds ip floor) (cidr : Cidr4) :
    ∃ added ip',
      Host.add4 (StackEffect.Tx.ipMem R MB) ip.host cidr = ok (added, ip'.host) ∧
      applyIpRoutesCall ip (.add4 cidr) = ok ip' ∧
      IpConfigStable ip ip' ∧ IpLiveBounds ip' floor ∧
      ip'.host.icmp = ip.host.icmp ∧ ip'.host.config = ip.host.config ∧
      ip'.host.v6 = ip.host.v6 ∧ ip'.host.v6_len = ip.host.v6_len ∧
      ip'.host.routes4 = ip.host.routes4 ∧ ip'.host.routes4_len = ip.host.routes4_len ∧
      ip'.host.routes6 = ip.host.routes6 ∧ ip'.host.routes6_len = ip.host.routes6_len ∧
      ip'.host.six = ip.host.six ∧ ip'.host.redirect4_set = ip.host.redirect4_set ∧
      ip'.host.redirect4_gw = ip.host.redirect4_gw ∧ ip'.host.has_pmtu4 = ip.host.has_pmtu4 ∧
      ip'.host.pmtu4 = ip.host.pmtu4 ∧ ip'.host.address_limits = ip.host.address_limits ∧
      ip'.host.route_limits = ip.host.route_limits ∧
      (added = true → liveAddrs4 ip' = liveAddrs4 ip ++ [cidr] ∧
        ∀ e ∈ liveAddrs4 ip', Addr4Ok (liveAddrs4 ip') e) ∧
      (added = false → liveAddrs4 ip' = liveAddrs4 ip) ∧
      (ip.host.v4_len.val < 4 → ip.host.v4_len.val < ip.host.address_limits.1.val →
        (∀ sl : Slice Cidr4, sl.val = liveAddrs4 ip ++ [cidr] →
          Ip.addrs_valid (StackEffect.Tx.ipMem R MB) sl (Array.to_slice (Std.Array.empty Cidr6)) = ok true) →
        added = true) := by
  have hs4 : (StackEffect.Tx.ipMem R MB).coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref ip.host.v4 =
      ok ip.host.v4.to_slice := rfl
  obtain ⟨back, hmut, hback⟩ := hb.memLaws.mut4 ip.host.v4 ip.host.v4.to_slice hs4
  have hlen4 : ip.host.v4.to_slice.length = 4 := by simp [Array.to_slice, Slice.length]
  by_cases full : (decide (ip.host.v4_len >= Slice.len ip.host.v4.to_slice) ||
      decide (ip.host.v4_len >= ip.host.address_limits.fst)) = true
  · let ip' : StackDriven.IpState R MB := { ip with host := { ip.host with v4 := back ip.host.v4.to_slice } }
    have hrun : Host.add4 (StackEffect.Tx.ipMem R MB) ip.host cidr = ok (false, ip'.host) := by
      rw [IpEffect.add4_eq, hmut, bind_ok]
      simp only [Std.uncurry_apply_pair]
      change (if (decide (ip.host.v4_len >= Slice.len ip.host.v4.to_slice) ||
          decide (ip.host.v4_len >= ip.host.address_limits.fst)) = true then _ else _) = _
      simp only [full, ↓reduceIte]; rfl
    have hval : (back ip.host.v4.to_slice).val = ip.host.v4.val := by
      have href : (back ip.host.v4.to_slice).to_slice = ip.host.v4.to_slice :=
        Result.ok_injective (hback ip.host.v4.to_slice rfl)
      simpa only [Array.val_to_slice] using congrArg Slice.val href
    refine ⟨false, ip', hrun, by simp [applyIpRoutesCall, hrun]; rfl, .refl ip,
      ⟨hb.memLaws, hb.v4Len, hb.v6Len, hb.routes4Len, hb.routes6Len, hb.sixLen,
        hb.mtuGe, hb.mtuLe, hb.mtu6Ge, hb.mtu6Le, hb.icmpCountHalf⟩,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      fun hc => Bool.noConfusion hc, fun _ => by simp [ip', liveAddrs4, hval],
      fun hlt4 hltLim _ => by
        simp only [Bool.or_eq_true, decide_eq_true_eq] at full
        rcases full with h1 | h2
        · have : ip.host.v4_len.val ≥ 4 := by simpa [Slice.len_val, hlen4] using h1
          omega
        · have : ip.host.v4_len.val ≥ ip.host.address_limits.1.val := h2; omega⟩
  · have hlt : ip.host.v4_len.val < ip.host.v4.to_slice.length := by
      have : ¬ (ip.host.v4_len >= Slice.len ip.host.v4.to_slice) := fun h => full (by simp [h])
      scalar_tac
    obtain ⟨kept, hkept, _⟩ := Library.ok_of_spec (Slice.index_usize_spec ip.host.v4.to_slice ip.host.v4_len hlt)
    obtain ⟨s4', hupd, hs4'_eq⟩ := Library.ok_of_spec (Slice.update_spec ip.host.v4.to_slice ip.host.v4_len cidr hlt)
    have hlen' : s4'.length = ip.host.v4.to_slice.length := by rw [hs4'_eq]; simp [Slice.set, Slice.length]
    have hval' : s4'.val = ip.host.v4.val.set ip.host.v4_len.val cidr := by simp only [hs4'_eq, Slice.set, Slice.setAtNat, Slice.from_val, Array.val_to_slice]
    obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec (Usize.add_spec (x := ip.host.v4_len) (y := 1#usize) (by scalar_tac))
    have hi1v' : i1.val = ip.host.v4_len.val + 1 := by simpa using hi1v
    obtain ⟨held, hheld, hheldv, _⟩ := Library.ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := i1 } s4' (by show i1.val ≤ s4'.length; omega))
    have hheld' : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Cidr4) s4' { «end» := i1 } = ok held := hheld
    have hheldVal : held.val = liveAddrs4 ip ++ [cidr] := by
      rw [show held.val = s4'.val.take i1.val by simpa [List.slice] using hheldv, hval', hi1v']
      exact IpLayerSix.take_set_succ ip.host.v4.val ip.host.v4_len.val cidr (by simpa [Slice.length] using hlt)
    obtain ⟨valid, hvalid, hvalidSpec⟩ := Library.ok_of_spec (addrs_valid_spec (StackEffect.Tx.ipMem R MB) held (Array.to_slice (Std.Array.empty Cidr6)))
    obtain ⟨s4'', hupd', hs4''_eq⟩ := Library.ok_of_spec (Slice.update_spec s4' ip.host.v4_len kept (by omega))
    have hrun : Host.add4 (StackEffect.Tx.ipMem R MB) ip.host cidr =
        (if valid then ok (true, { ip.host with v4 := back s4', v4_len := i1 })
         else ok (false, { ip.host with v4 := back s4'' })) := by
      rw [IpEffect.add4_eq, hmut, bind_ok]; simp only [Std.uncurry_apply_pair]
      change (if (decide (ip.host.v4_len >= Slice.len ip.host.v4.to_slice) ||
          decide (ip.host.v4_len >= ip.host.address_limits.fst)) = true then _ else _) = _
      simp only [full, Bool.false_eq_true, ↓reduceIte, hkept, hupd, hi1, hheld', hvalid, hupd', bind_ok]
    cases valid with
    | false =>
      let ip' : StackDriven.IpState R MB := { ip with host := { ip.host with v4 := back s4'' } }
      have hlen'' : s4''.length = ip.host.v4.to_slice.length := by rw [hs4''_eq]; simp [Slice.set, Slice.length, hlen']
      have htake : (back s4'').val.take ip.host.v4_len.val = ip.host.v4.val.take ip.host.v4_len.val := by
        have href : (back s4'').to_slice = s4'' := Result.ok_injective (hback s4'' hlen'')
        have hv : (back s4'').val = s4''.val := by simpa only [Array.val_to_slice] using congrArg Slice.val href
        rw [hv, show s4''.val = s4'.val.set ip.host.v4_len.val kept from by simp only [hs4''_eq, Slice.set, Slice.setAtNat, Slice.from_val], hval']
        apply List.ext_getElem
        · simp [List.length_take, List.length_set]
        · intro k hk1 _; simp only [List.length_take, List.length_set] at hk1
          have hne : ip.host.v4_len.val ≠ k := by omega
          simp [List.getElem_take, hne]
      refine ⟨false, ip', by rw [hrun]; rfl, by simp [applyIpRoutesCall, hrun]; rfl, .refl ip,
        ⟨hb.memLaws, hb.v4Len, hb.v6Len, hb.routes4Len, hb.routes6Len, hb.sixLen,
          hb.mtuGe, hb.mtuLe, hb.mtu6Ge, hb.mtu6Le, hb.icmpCountHalf⟩,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        fun hc => Bool.noConfusion hc, fun _ => htake,
        fun _ _ hV => by have hT := hV held hheldVal; rw [hvalid, ok.injEq] at hT; exact hT⟩
    | true =>
      let ip' : StackDriven.IpState R MB := { ip with host := { ip.host with v4 := back s4', v4_len := i1 } }
      have href : (back s4').to_slice = s4' := Result.ok_injective (hback s4' hlen')
      have hv : (back s4').val = s4'.val := by simpa only [Array.val_to_slice] using congrArg Slice.val href
      have htake : liveAddrs4 ip' = liveAddrs4 ip ++ [cidr] := by
        change (back s4').val.take i1.val = liveAddrs4 ip ++ [cidr]; rw [hv, hval', hi1v']
        exact IpLayerSix.take_set_succ ip.host.v4.val ip.host.v4_len.val cidr (by simpa [Slice.length] using hlt)
      refine ⟨true, ip', by rw [hrun]; rfl, by simp [applyIpRoutesCall, hrun]; rfl, .refl ip,
        ⟨hb.memLaws, by show i1.val ≤ 4; omega, hb.v6Len, hb.routes4Len, hb.routes6Len, hb.sixLen,
          hb.mtuGe, hb.mtuLe, hb.mtu6Ge, hb.mtu6Le, hb.icmpCountHalf⟩,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        fun _ => ⟨htake, by rw [htake, ← hheldVal]; exact (hvalidSpec rfl).1⟩,
        fun hc => Bool.noConfusion hc, fun _ _ _ => rfl⟩

/-- 3. `.setRouter4 gw4` updates only `config.gateway4` and frames every other field. -/
theorem apply_setRouter4_exact {floor : Nat} {ip : StackDriven.IpState R MB} (hb : IpLiveBounds ip floor) (gw4 : U32) :
    let ip' : StackDriven.IpState R MB :=
      { ip with host := { ip.host with config := { ip.host.config with gateway4 := gw4 } } }
    applyIpRoutesCall ip (.setRouter4 gw4) = ok ip' ∧
    liveGateway4 ip' = gw4 ∧ liveAddrs4 ip' = liveAddrs4 ip ∧
    liveRoutes4 ip' = liveRoutes4 ip ∧ liveRoutes6 ip' = liveRoutes6 ip ∧
    liveAddrs6 ip' = liveAddrs6 ip ∧ liveGateway6 ip' = liveGateway6 ip ∧
    ip'.host.icmp = ip.host.icmp ∧ IpConfigStable ip ip' ∧ IpLiveBounds ip' floor :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, .refl ip,
    ⟨hb.memLaws, hb.v4Len, hb.v6Len, hb.routes4Len, hb.routes6Len, hb.sixLen,
      hb.mtuGe, hb.mtuLe, hb.mtu6Ge, hb.mtu6Le, hb.icmpCountHalf⟩⟩

/-- 4. `.installRoutes routing` installs the ordered clipped prefixes of `routes4`
and `routes6`, framing `IpConfigStable`, `host.icmp`, addresses, gateways, and `six`. -/
theorem apply_installRoutes_exact {floor : Nat} {ip : StackDriven.IpState R MB} (hb : IpLiveBounds ip floor)
    (routing : Routing) :
    ∃ ip',
      applyIpRoutesCall ip (.installRoutes routing) = ok ip' ∧
      IpConfigStable ip ip' ∧ IpLiveBounds ip' floor ∧
      ip'.host.routes4_len.val = min routing.routes4_len.val (min 8 ip.host.route_limits.1.val) ∧
      ip'.host.routes6_len.val = min routing.routes6_len.val (min 8 ip.host.route_limits.2.val) ∧
      liveRoutes4 ip' = routing.routes4.val.take ip'.host.routes4_len.val ∧
      liveRoutes6 ip' = routing.routes6.val.take ip'.host.routes6_len.val ∧
      ip'.host.icmp = ip.host.icmp ∧ ip'.host.config = ip.host.config ∧
      ip'.host.v4 = ip.host.v4 ∧ ip'.host.v4_len = ip.host.v4_len ∧
      ip'.host.v6 = ip.host.v6 ∧ ip'.host.v6_len = ip.host.v6_len ∧
      ip'.host.six = ip.host.six ∧ ip'.host.redirect4_set = ip.host.redirect4_set ∧
      ip'.host.redirect4_gw = ip.host.redirect4_gw ∧ ip'.host.has_pmtu4 = ip.host.has_pmtu4 ∧
      ip'.host.pmtu4 = ip.host.pmtu4 := by
  obtain ⟨t4, c4, t6, c6, hinst, hc4, hc6, hp4, hp6⟩ :=
    StackEffect.install_routes_readback ip.host routing
  let ip' : StackDriven.IpState R MB :=
    { ip with host := StackEffect.withRoutes6 (StackEffect.withRoutes4 ip.host t4 c4) t6 c6 }
  refine ⟨ip', by simp [applyIpRoutesCall, ip', hinst], .refl ip,
    ⟨hb.memLaws, hb.v4Len, hb.v6Len, by show c4.val ≤ 8; omega, by show c6.val ≤ 8; omega,
      hb.sixLen, hb.mtuGe, hb.mtuLe, hb.mtu6Ge, hb.mtu6Le, hb.icmpCountHalf⟩,
    hc4, hc6, by simp [ip', liveRoutes4, StackEffect.withRoutes6, StackEffect.withRoutes4, hp4],
    by simp [ip', liveRoutes6, StackEffect.withRoutes6, hp6],
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- 5. `.configured` clears `last4`, `last6`, `redirect4_set`, `redirect4_gw`,
`has_pmtu4`, fills every `pmtu4` slot with `NO_PMTU4`, and recomputes `payload_max`,
while preserving `IpConfigStable`, `host.icmp`, addresses, gateways, routes, and `six`. -/
theorem apply_configured_exact {floor : Nat} {ip : StackDriven.IpState R MB} (hb : IpLiveBounds ip floor) :
    ∃ ip',
      applyIpRoutesCall ip .configured = ok ip' ∧
      IpConfigStable ip ip' ∧ IpLiveBounds ip' floor ∧
      ip'.host.redirect4_set = false ∧ ip'.host.redirect4_gw = 0#u32 ∧
      ip'.host.has_pmtu4 = false ∧
      ip'.host.last4 = (0#u32, none) ∧ ip'.host.last6 = (0#u128, 0#u128, none) ∧
      (∀ row ∈ ip'.host.pmtu4.val, row = NO_PMTU4) ∧
      ip'.host.payload_max.1.val = ip.host.config.mtu.val - 20 ∧
      ip'.host.payload_max.2.val = min (IpLayerPmtu.hostMtu6 ip.host - 40) 65535 ∧
      ip'.host.icmp = ip.host.icmp ∧ ip'.host.config = ip.host.config ∧
      ip'.host.v4 = ip.host.v4 ∧ ip'.host.v4_len = ip.host.v4_len ∧
      ip'.host.v6 = ip.host.v6 ∧ ip'.host.v6_len = ip.host.v6_len ∧
      ip'.host.routes4 = ip.host.routes4 ∧ ip'.host.routes4_len = ip.host.routes4_len ∧
      ip'.host.routes6 = ip.host.routes6 ∧ ip'.host.routes6_len = ip.host.routes6_len ∧
      ip'.host.six = ip.host.six := by
  obtain ⟨slots, back, _, hMut0, hBackRef0⟩ := hb.memLaws.lawP4 ip.host.pmtu4
  obtain ⟨cleared, hFill, hClrLen, hEmpty⟩ := Library.ok_of_spec
    (core.slice.Slice.fill.spec PathMtu4.Insts.CoreCloneClone slots NO_PMTU4
      (by change (ok NO_PMTU4 : Result PathMtu4) ⦃ e => e = NO_PMTU4 ⦄; simp))
  obtain ⟨p4, hp4, hp4v⟩ := Library.ok_of_spec (poll_payload_limits_at_most_65535 ip.host.config.mtu hb.mtuLe)
  obtain ⟨m6, hm6Call, hm6Val⟩ := IpLayerPmtu.host_mtu6_spec (StackEffect.Tx.ipMem R MB)
    (IpEffect.clearedHost ip.host (back cleared))
  have hm6Hi : m6.val ≤ 65535 := by rw [hm6Val]; exact hb.mtu6Le
  obtain ⟨p6, hp6, hp6v⟩ := Library.ok_of_spec (poll_payload_limits_at_most_65535 m6 hm6Hi)
  let ip' : StackDriven.IpState R MB :=
    { ip with host := { IpEffect.clearedHost ip.host (back cleared) with payload_max := (p4.1, p6.2) } }
  have hrun : Ip.configured (StackEffect.Tx.ipMem R MB) ip = ok ip' :=
    IpEffect.configured_of_run (StackEffect.Tx.ipMem R MB) ip ip'
      (w := ⟨slots, cleared, back, p4.1, p4.2, m6, p6.1, p6.2⟩) ⟨hMut0, hFill, hp4, hm6Call, hp6, rfl⟩
  have hBackSlice : (back cleared).to_slice = cleared := Result.ok_injective (hBackRef0 cleared hClrLen)
  have hBackVal : (back cleared).val = cleared.val := by simpa only [Array.val_to_slice] using congrArg Slice.val hBackSlice
  have hAllNo : ∀ row ∈ (back cleared).val, row = NO_PMTU4 := fun row hmem => by
    rw [hBackVal, hEmpty, List.mem_replicate] at hmem; exact hmem.2
  have hMtu6Same : IpLayerPmtu.hostMtu6 (IpEffect.clearedHost ip.host (back cleared)) = IpLayerPmtu.hostMtu6 ip.host := rfl
  refine ⟨ip', hrun, .refl ip,
    ⟨hb.memLaws, hb.v4Len, hb.v6Len, hb.routes4Len, hb.routes6Len, hb.sixLen,
      hb.mtuGe, hb.mtuLe, hb.mtu6Ge, hb.mtu6Le, hb.icmpCountHalf⟩,
    rfl, rfl, rfl, rfl, rfl, hAllNo, hp4v.1, by have := hb.mtu6Le; rw [hp6v.2, hm6Val, hMtu6Same]; omega,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### Exact `Ip.configure6` helper lemmas -/

private theorem configure6_const_eight : CONFIGURED6 = ok 8#usize := by
  unfold CONFIGURED6 fictionet_layer_ip.ADDRESSES
  obtain ⟨v, hv, hval⟩ := Library.ok_of_spec (Usize.mul_spec (x := 2#usize) (y := 4#usize) (by scalar_tac))
  rw [hv, ok.injEq]; exact UScalar.eq_of_val_eq (by simpa using hval)

private theorem configure6_loop_spec (addrs6 : Slice Cidr6) :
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
    rw [Ip.configure6_loop, configure6_const_eight, bind_ok]; simp only [hge, Bool.false_eq_true, ↓reduceIte]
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
      rw [h1, ha'v, Array.set_val_eq, IpLayerSix.take_set_succ _ _ _ (by omega), hA, List.take_succ_eq_append_getElem hltA, hcv]
    have hAs1 : six1.assigned.val.take idx1.val = List.replicate idx1.val false := by
      show as'.val.take idx1.val = List.replicate idx1.val false
      rw [h1, has'v, Array.set_val_eq, IpLayerSix.take_set_succ _ _ _ (by omega), hAs, List.replicate_succ']
    have hDp1 : six1.deprecated.val.take idx1.val = List.replicate idx1.val false := by
      show dp'.val.take idx1.val = List.replicate idx1.val false
      rw [h1, hdp'v, Array.set_val_eq, IpLayerSix.take_set_succ _ _ _ (by omega), hDp, List.replicate_succ']
    obtain ⟨six', at_, hloop, hat, hrt, hch, htake, hasF, hdpF⟩ := ih six1 idx1 (by omega) (by omega) hA1 hAs1 hDp1
    refine ⟨six', at_, ?_, hat, hrt, hch, htake, hasF, hdpF⟩
    rw [Ip.configure6_loop, configure6_const_eight, bind_ok]
    have hcond : ((idx < Slice.len addrs6) && (idx < 8#usize)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨by show idx.val < addrs6.length; omega, by show idx.val < 8; omega⟩
    simp only [hcond, ↓reduceIte, hc, ha', has', hdp', hidx1, bind_ok]; exact hloop

private theorem hold6_loop_unassigned (dep : Bool) (host : StackHost R MB) (hLen : host.six.len.val ≤ 8)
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
      simp only [List.getElem?_take_of_lt hlt, List.getElem?_eq_getElem (by omega : idx.val < host.six.assigned.val.length),
        List.getElem?_replicate, hlt, ↓reduceIte, Option.some.injEq] at hget
      exact hbv.trans hget
    rw [Host.hold6_loop]
    have hcond : idx < host.six.len := hlt
    simp only [hcond, ↓reduceIte, hb, hd, hbf, Bool.false_and, Bool.false_eq_true, bind_ok, hidx1]
    exact ih idx1 (by omega) (by omega)

private theorem hold6_unassigned (dep : Bool) (host : StackHost R MB) (hLen : host.six.len.val ≤ 8)
    (hUnas : host.six.assigned.val.take host.six.len.val = List.replicate host.six.len.val false) :
    Host.hold6 (StackEffect.Tx.ipMem R MB) host dep = ok host := by
  unfold Host.hold6
  rw [hold6_loop_unassigned dep host hLen hUnas host.six.len.val 0#usize (by simp) (Nat.zero_le _), Host.hold6_loop]
  simp only [(by scalar_tac : ¬ (host.six.len < host.six.len)), ↓reduceIte, bind_ok]
  cases host with | mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ six _ _ _ _ => cases six; rfl

/-- 6. `.configure6 now addrs6 router6` writes up to 8 unassigned IPv6 addresses
and `router6`, clears `v6_len := 0` (`liveAddrs6 = []`), sets
`liveGateway6 = gatewayOf six'`, clears `last6`, and revalidates `host.icmp`
whenever `routes6_len = 0#usize ∨ icmp.len = 0#usize` (exact scope boundary:
when `routes6_len > 0 ∧ icmp.len > 0`, `Host.revalidate_owed6` consults static
IPv6 routes outside `revalidate_frame6`). -/
theorem apply_configure6_exact {floor : Nat} {ip : StackDriven.IpState R MB} (hb : IpLiveBounds ip floor)
    {fs : List StackBoundary.Frame} (howed : Owes (StackEffect.Tx.ipMem R MB) ip.host.icmp fs)
    (hScope : ip.host.routes6_len = 0#usize ∨ ip.host.icmp.len = 0#usize)
    (now : U64) (addrs6 : Slice Cidr6) (router6 : U128) :
    ∃ ip',
      applyIpRoutesCall ip (.configure6 now addrs6 router6) = ok ip' ∧
      IpConfigStable ip ip' ∧ IpLiveBounds ip' floor ∧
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
  obtain ⟨six1, at_, hloop, hat, hrt, _, htake, hasF, hdpF⟩ :=
    configure6_loop_spec addrs6 (min addrs6.length 8) ip.host.six 0#usize (by simp) (Nat.zero_le _)
      rfl rfl rfl
  let six2 : Configured6 := { six1 with len := at_, gateway := router6 }
  have hLen2 : six2.len.val ≤ 8 := by show at_.val ≤ 8; omega
  let h0 : StackHost R MB := { ip.host with v6_len := 0#usize, six := six2 }
  have hh0 : Host.hold6 (StackEffect.Tx.ipMem R MB) h0 false = ok h0 := hold6_unassigned false h0 hLen2 hasF
  have hh1 : Host.hold6 (StackEffect.Tx.ipMem R MB) h0 true = ok h0 := hold6_unassigned true h0 hLen2 hasF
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
      hat, rfl, hrt, htake, hasF, hdpF, rfl, rfl, rfl, rfl, rfl, rfl, rfl, howed⟩
  · have hr6 : ip.host.routes6_len = 0#usize := hScope.resolve_right hz
    obtain ⟨updated, hRev⟩ := IpLayerDropTo.revalidate_owed6_spec (StackEffect.Tx.ipMem R MB) hb.memLaws
      hA now ip.host.v6.to_slice rfl (Nat.zero_le _) hr6 fs howed hb.icmpCountHalf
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
      by show updated.six.addresses.val.take updated.six.len.val = addrs6.val.take updated.six.len.val; rw [h6]; exact htake,
      by show updated.six.assigned.val.take updated.six.len.val = List.replicate updated.six.len.val false; rw [h6]; exact hasF,
      by show updated.six.deprecated.val.take updated.six.len.val = List.replicate updated.six.len.val false; rw [h6]; exact hdpF,
      by change updated.v6.val.take updated.v6_len.val = []; rw [hu]; rfl,
      by change updated.config.gateway6 = IpLayerSix.gatewayOf { updated.six with changes := _ }; rw [hu]; rfl,
      by show updated.last6 = _; rw [hu],
      by change updated.v4.val.take updated.v4_len.val = ip.host.v4.val.take ip.host.v4_len.val; rw [hu],
      by change updated.config.gateway4 = ip.host.config.gateway4; rw [hu],
      by change updated.routes4.val.take updated.routes4_len.val = ip.host.routes4.val.take ip.host.routes4_len.val; rw [hu],
      by change updated.routes6.val.take updated.routes6_len.val = ip.host.routes6.val.take ip.host.routes6_len.val; rw [hu],
      by
        have hEqOw : IpLayerDropTo.revalidate_frame6 (liveGateway6 ip') [] =
            IpLayerDropTo.revalidate_frame6 hA.config.gateway6 (ip.host.v6.to_slice.val.take hA.v6_len.val) := by
          have : liveGateway6 ip' = hA.config.gateway6 := by change updated.config.gateway6 = _; rw [hu]
          rw [this]; rfl
        rw [hEqOw]; exact hRev.owes⟩

end NativeFrames

/-! ## Concrete IPv4 Replacement + Nonempty Installed Route Witness -/

section ConcreteWitness

def oldCidr4 : Cidr4 := ⟨0x0a000002#u32, 24#u8⟩
def oldGw4 : U32 := 0x0a000001#u32
def newCidr4 : Cidr4 := ⟨0xc0a80102#u32, 24#u8⟩
def newGw4 : U32 := 0xc0a80101#u32
def staticRoute4 : routes.Route4 := ⟨0xac100000#u32, 16#u8, 0xc0a801fe#u32, core.num.U64.MAX⟩
def dstOnLinkNew : U32 := 0xc0a80109#u32
def dstOffLink : U32 := 0x08080808#u32
def dstRouted : U32 := 0xac100509#u32

/-- `Ip.addrs_valid` accepts the single concrete replacement address `192.168.1.2/24`. -/
theorem addrs_valid_newCidr4 {R MB : Usize} (sl : Slice Cidr4) (h : sl.val = [newCidr4]) :
    Ip.addrs_valid (StackEffect.Tx.ipMem R MB) sl (Array.to_slice (Std.Array.empty Cidr6)) = ok true := by
  have hlen : Slice.len sl = 1#usize := UScalar.eq_of_val_eq (by show sl.val.length = 1; rw [h]; rfl)
  have h0 : Slice.index_usize sl 0#usize = ok newCidr4 := by
    obtain ⟨x, hx, hxv⟩ := Library.ok_of_spec (Slice.index_usize_spec sl 0#usize (by show 0 < sl.val.length; rw [h]; decide))
    rw [hx, ok.injEq]; exact hxv.trans (by simp [h])
  have hlt0 : (0#usize < Slice.len sl) = true := by rw [hlen]; decide
  have hge1 : ¬ (1#usize < Slice.len sl) := by rw [hlen]; decide
  have hsh : newCidr4.address >>> 24#i32 = ok 192#u32 := by
    have hsp : newCidr4.address >>> 24#i32 ⦃ v => v.val = newCidr4.address.val / 2 ^ 24 ⦄ := by
      step as ⟨v, hv⟩; rw [hv, Nat.shiftRight_eq_div_pow]
    obtain ⟨v, hv, hvv⟩ := Library.ok_of_spec hsp
    rw [hv, ok.injEq]; exact UScalar.eq_of_val_eq (by simpa [newCidr4] using hvv)
  have hmask : mask4 24#u8 = ok 0xffffff00#u32 := by
    obtain ⟨m, hm, hmv⟩ := Library.ok_of_spec (mask4_spec 24#u8)
    rw [hm, ok.injEq]; exact UScalar.eq_of_val_eq (by simpa [maskOf, RfcFormIpReading.ipMask4] using congrArg BitVec.toNat hmv)
  have h01 : (0#usize : Usize) + 1#usize = ok 1#usize := by
    obtain ⟨v, hv, hvv⟩ := Library.ok_of_spec (Usize.add_spec (x := 0#usize) (y := 1#usize) (by scalar_tac))
    rw [hv, ok.injEq]; exact UScalar.eq_of_val_eq (by simpa using hvv)
  have hInner1 : Ip.addrs_valid_loop0_loop0 sl true newCidr4.address 1#usize = ok true := by
    conv_lhs => rw [Ip.addrs_valid_loop0_loop0]
    simp only [hge1, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  have hInner : Ip.addrs_valid_loop0_loop0 sl true newCidr4.address 0#usize = ok true := by
    conv_lhs => rw [Ip.addrs_valid_loop0_loop0]
    simp only [(by simp [hlt0] : ((0#usize < Slice.len sl) && true) = true), ↓reduceIte, h0, newCidr4, bind_ok]
    simp only [(by decide : (24#u8 < 31#u8) = true), ↓reduceIte, hmask, bind_ok, lift,
      (by decide : ¬ (0xc0a80102#u32 = ((0xc0a80102#u32 &&& 0xffffff00#u32) ||| ~~~0xffffff00#u32))), h01]
    exact hInner1
  have hOuter1 : Ip.addrs_valid_loop0 sl true 1#usize = ok true := by
    conv_lhs => rw [Ip.addrs_valid_loop0]
    simp only [hge1, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  have hOuter : Ip.addrs_valid_loop0 sl true 0#usize = ok true := by
    conv_lhs => rw [Ip.addrs_valid_loop0]
    simp only [(by simp [hlt0] : ((0#usize < Slice.len sl) && true) = true), ↓reduceIte, h0, bind_ok, hsh]
    have hcond2 : ((((newCidr4.«prefix» > 32#u8) || (192#u32 = 0#u32)) || (192#u32 = 127#u32)) || (192#u32 >= 224#u32)) = false := by decide
    have hok2 : (if (((newCidr4.«prefix» > 32#u8) || (192#u32 = 0#u32)) || (192#u32 = 127#u32)) || (192#u32 >= 224#u32)
        then ok false else ok true : Result Bool) = ok true := by simp only [hcond2, Bool.false_eq_true, ↓reduceIte]
    rw [hok2, bind_ok]
    have hok3 : (if true = true then if newCidr4.«prefix» < 31#u8 then do
        let m ← mask4 newCidr4.«prefix»; let i2 ← lift (newCidr4.address &&& m); let i3 ← lift (~~~m)
        let bcast ← lift (i2 ||| i3); if bcast = core.num.U32.MAX then ok false else ok true
      else ok true else ok true : Result Bool) = ok true := by
      have hlt31 : newCidr4.«prefix» < 31#u8 := by decide
      have hm : mask4 newCidr4.«prefix» = ok 0xffffff00#u32 := hmask
      simp only [↓reduceIte, hlt31, hm, bind_ok, lift,
        (by decide : ¬ (((newCidr4.address &&& 0xffffff00#u32) ||| ~~~0xffffff00#u32) = core.num.U32.MAX))]
    rw [hok3, bind_ok, hInner, bind_ok, h01, bind_ok]; exact hOuter1
  unfold Ip.addrs_valid; rw [hOuter, bind_ok, Ip.addrs_valid_loop1]
  simp only [(by simp [Array.to_slice, Std.Array.empty, Slice.len] : ¬ (0#usize < Slice.len (Array.to_slice (Std.Array.empty Cidr6)))),
    decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

private theorem direct4_hostOf_indep (c₁ c₂ : Config) (e4 : List Cidr4) (src dst : List UInt8) :
    direct4 (hostOf c₁ e4 [] [] []) src dst = direct4 (hostOf c₂ e4 [] [] []) src dst := by
  simp only [direct4, connected4, sameNet4, broadcastTo4, hostOf, RfcFormIpReading.ipHostOf]

private def dummyCfg (gw4 : U32) : Config :=
  { gateway4 := gw4, gateway6 := 0#u128, hop_limit := 64#u8, mtu := 1500#usize,
    reassembly_timeout_ms := 60000#u64, loopback := false, any_ip := false,
    path_mtu_expiry_ms := (600000#u64, 300000#u64) }

private theorem hop4_indep_cfg (c : Config) (e4 : List Cidr4) (sg : Option U32) (src dst : U32) (tos : U8) :
    hop4WithStatic c e4 none sg src dst tos = hop4WithStatic (dummyCfg c.gateway4) e4 none sg src dst tos := by
  unfold hop4WithStatic
  rw [direct4_hostOf_indep c (dummyCfg c.gateway4) e4]
  cases sg <;> rfl

/-- Concrete native witness for a real IPv4 address + default-router replacement
and nonempty installed static route (`10.0.0.2/24, gw 10.0.0.1` →
`192.168.1.2/24, gw 192.168.1.1, route 172.16.0.0/16 via 192.168.1.254`),
showing before/mid/after lookups and exact preservation of `IpConfigStable` and
`host.icmp`. -/
theorem ipv4_replace_and_route_native_witness {R MB : Usize}
    {ip₀ : StackDriven.IpState R MB} (hb : IpLiveBounds ip₀)
    (hV4 : liveAddrs4 ip₀ = [oldCidr4]) (hGw : liveGateway4 ip₀ = oldGw4)
    (hR4 : ip₀.host.routes4_len = 0#usize) (hRedir : ip₀.host.redirect4_set = false)
    (hAddrLim : 1 ≤ ip₀.host.address_limits.1.val) (hRouteLim : 1 ≤ ip₀.host.route_limits.1.val)
    {routing : Routing} (hRoutingLen : routing.routes4_len = 1#usize)
    (hRouting0 : routing.routes4.val[0]? = some staticRoute4) :
    ∃ ip₁ ip₂ ip₃ ip₄ ip₅,
      applyIpRoutesCall ip₀ .clearAddrs4 = ok ip₁ ∧
      applyIpRoutesCall ip₁ (.add4 newCidr4) = ok ip₂ ∧
      applyIpRoutesCall ip₂ (.setRouter4 newGw4) = ok ip₃ ∧
      applyIpRoutesCall ip₃ (.installRoutes routing) = ok ip₄ ∧
      applyIpRoutesCall ip₄ .configured = ok ip₅ ∧
      liveAddrs4 ip₁ = [] ∧
      liveAddrs4 ip₅ = [newCidr4] ∧ liveGateway4 ip₅ = newGw4 ∧
      ip₅.host.routes4_len = 1#usize ∧ liveRoutes4 ip₅ = [staticRoute4] ∧
      IpConfigStable ip₀ ip₅ ∧ ip₅.host.icmp = ip₀.host.icmp ∧ IpLiveBounds ip₅ ∧
      (∀ now : U64,
        Host.next_hop4_for_at (StackEffect.Tx.ipMem R MB) ip₀.host oldCidr4.address dstOffLink 0#u8 now = ok (some oldGw4) ∧
        Host.next_hop4_for_at (StackEffect.Tx.ipMem R MB) ip₀.host oldCidr4.address dstRouted 0#u8 now = ok (some oldGw4)) ∧
      (∀ now : U64, now.val < core.num.U64.MAX.val →
        Host.next_hop4_for_at (StackEffect.Tx.ipMem R MB) ip₅.host newCidr4.address dstOnLinkNew 0#u8 now = ok (some dstOnLinkNew) ∧
        Host.next_hop4_for_at (StackEffect.Tx.ipMem R MB) ip₅.host newCidr4.address dstOffLink 0#u8 now = ok (some newGw4) ∧
        Host.next_hop4_for_at (StackEffect.Tx.ipMem R MB) ip₅.host newCidr4.address dstRouted 0#u8 now = ok (some 0xc0a801fe#u32)) := by
  obtain ⟨h1, hv1, -, -, -, -, -, hicmp1, hst1, hb1⟩ := apply_clearAddrs4_exact hb
  set ip₁ : StackDriven.IpState R MB := { ip₀ with host := { ip₀.host with v4_len := 0#usize } }
  obtain ⟨added, ip₂, -, h2, hst2, hb2, hicmp2, -, -, -, -, -, -, -, -, -, -, -, -, -, hrl2, hAddTrue, -, hWillAdd⟩ :=
    apply_add4_exact hb1 newCidr4
  have hAdded : added = true :=
    hWillAdd (by show 0 < 4; omega) (by show 0 < ip₀.host.address_limits.1.val; omega)
      (fun sl hsl => addrs_valid_newCidr4 sl (by simpa [hv1] using hsl))
  have hv2 : liveAddrs4 ip₂ = [newCidr4] := by simpa [hv1] using (hAddTrue hAdded).1
  obtain ⟨h3, -, -, -, -, -, -, hicmp3, hst3, hb3⟩ := apply_setRouter4_exact hb2 newGw4
  set ip₃ : StackDriven.IpState R MB :=
    { ip₂ with host := { ip₂.host with config := { ip₂.host.config with gateway4 := newGw4 } } }
  obtain ⟨ip₄, h4, hst4, hb4, hr4Len, -, hr4Live, -, hicmp4, hcfg4, hv4_4, hv4l_4, -, -, -, -, -, -, -⟩ :=
    apply_installRoutes_exact hb3 routing
  obtain ⟨ip₅, h5, hst5, hb5, hred5, -, -, -, -, -, -, -, hicmp5, hcfg5, hv4_5, hv4l_5, -, -, hr4_5, hr4l_5, -, -, -⟩ :=
    apply_configured_exact hb4
  have hr4Len5 : ip₅.host.routes4_len = 1#usize := by
    apply UScalar.eq_of_val_eq; rw [hr4l_5, hr4Len, hRoutingLen]
    have : ip₃.host.route_limits.1.val = ip₀.host.route_limits.1.val := by
      show ip₂.host.route_limits.1.val = ip₀.host.route_limits.1.val; rw [hrl2]
    rw [this]; show min 1 (min 8 ip₀.host.route_limits.1.val) = 1; omega
  have hr4Live5 : liveRoutes4 ip₅ = [staticRoute4] := by
    change ip₅.host.routes4.val.take ip₅.host.routes4_len.val = [staticRoute4]
    rw [hr4_5, hr4l_5]; change liveRoutes4 ip₄ = [staticRoute4]
    rw [hr4Live, show ip₄.host.routes4_len.val = 1 by rw [← hr4l_5, hr4Len5]; rfl]
    cases hlist : routing.routes4.val with
    | nil => simp [hlist] at hRouting0
    | cons r0 _ => simp only [hlist, List.getElem?_cons_zero, Option.some.injEq] at hRouting0; simp [hRouting0]
  have hv5 : liveAddrs4 ip₅ = [newCidr4] := by
    change ip₅.host.v4.val.take ip₅.host.v4_len.val = [newCidr4]
    rw [hv4_5, hv4l_5, hv4_4, hv4l_4]; exact hv2
  have hgw5 : liveGateway4 ip₅ = newGw4 := by change ip₅.host.config.gateway4 = newGw4; rw [hcfg5, hcfg4]
  refine ⟨ip₁, ip₂, ip₃, ip₄, ip₅, h1, h2, h3, h4, h5, hv1, hv5, hgw5, hr4Len5, hr4Live5,
    (hst1.trans hst2).trans (hst3.trans (hst4.trans hst5)),
    by rw [hicmp5, hicmp4, hicmp3, hicmp2, hicmp1], hb5, ?_, ?_⟩
  · intro now
    have hred0 : redirOf ip₀.host = none := by simp [redirOf, hRedir]
    have hgw0 : ip₀.host.config.gateway4 = oldGw4 := hGw
    constructor
    · obtain ⟨sg, hlpm, hrun⟩ := ip_next_hop4_live_lookup hb oldCidr4.address dstOffLink 0#u8 now
      have hsg : sg = none := by cases sg with | none => rfl | some _ => simp [LongestPrefixRoute4, liveRoutes4, hR4] at hlpm
      rw [hrun, hsg, hV4, hred0, hop4_indep_cfg, hgw0, ok.injEq]; decide
    · obtain ⟨sg, hlpm, hrun⟩ := ip_next_hop4_live_lookup hb oldCidr4.address dstRouted 0#u8 now
      have hsg : sg = none := by cases sg with | none => rfl | some _ => simp [LongestPrefixRoute4, liveRoutes4, hR4] at hlpm
      rw [hrun, hsg, hV4, hred0, hop4_indep_cfg, hgw0, ok.injEq]; decide
  · intro now hnowLt
    have hred5' : redirOf ip₅.host = none := by simp [redirOf, hred5]
    have hgw5' : ip₅.host.config.gateway4 = newGw4 := hgw5
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨sg, _, hrun⟩ := ip_next_hop4_live_lookup hb5 newCidr4.address dstOnLinkNew 0#u8 now
      rw [hrun, hv5, hred5', hop4_indep_cfg, hgw5', ok.injEq]
      have hdir : direct4 (hostOf (dummyCfg newGw4) [newCidr4] [] [] []) (natBytes 4 newCidr4.address.val) (natBytes 4 dstOnLinkNew.val) = true := by decide
      simp [hop4WithStatic, hdir]
    · obtain ⟨sg, hlpm, hrun⟩ := ip_next_hop4_live_lookup hb5 newCidr4.address dstOffLink 0#u8 now
      have hsg : sg = none := by
        cases sg with | none => rfl | some g =>
          rw [hr4Live5] at hlpm; simp only [LongestPrefixRoute4, List.map_cons, List.map_nil, List.mem_singleton] at hlpm
          obtain ⟨r, hr, hmatch, _, _⟩ := hlpm; subst hr; exact absurd hmatch.2.2.2 (by decide)
      rw [hrun, hsg, hv5, hred5', hop4_indep_cfg, hgw5', ok.injEq]; decide
    · obtain ⟨sg, hlpm, hrun⟩ := ip_next_hop4_live_lookup hb5 newCidr4.address dstRouted 0#u8 now
      have hsg : sg = some 0xc0a801fe#u32 := by
        rw [hr4Live5] at hlpm
        cases sg with
        | none =>
          simp only [LongestPrefixRoute4, List.map_cons, List.map_nil, List.mem_singleton] at hlpm
          exact absurd (hlpm _ rfl) (fun h => h ⟨hnowLt, by decide, by decide, by decide⟩)
        | some g =>
          simp only [LongestPrefixRoute4, List.map_cons, List.map_nil, List.mem_singleton] at hlpm
          obtain ⟨r, hr, _, hgwEq, _⟩ := hlpm; subst hr
          exact congrArg some (UScalar.eq_of_val_eq (by simpa [UScalar.bv, staticRoute4] using congrArg BitVec.toNat hgwEq.symm))
      rw [hrun, hsg, hv5, hred5', hop4_indep_cfg, hgw5', ok.injEq]; decide

end ConcreteWitness

#print axioms IpLiveBounds.of_ipInv
#print axioms ip_next_hop4_live_lookup
#print axioms ip_next_hop6_live_lookup
#print axioms apply_clearAddrs4_exact
#print axioms apply_add4_exact
#print axioms apply_setRouter4_exact
#print axioms apply_installRoutes_exact
#print axioms apply_configured_exact
#print axioms apply_configure6_exact
#print axioms addrs_valid_newCidr4
#print axioms ipv4_replace_and_route_native_witness

end StackGlue.Poll
