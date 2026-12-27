import StackProofs.Top.Glue.PollIpPayloadLimits
import StackProofs.Top.Glue.PollEntryRoutesSpec
import IpLayer.Top.Configure6.Answers
import StackProofs.Effect.Stack.InstallRoutes
import IpLayer.Lemmas.Host.StaticRouteSelection
import IpLayer.Top.Routes.SameRows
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
(or rechecked by `configure6`), never discarded. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host
open IpLayerSix (reportedSix installedSix configure6_answers)

set_option autoImplicit false

namespace StackGlue.Poll

section LiveAccessors

variable {R MB : Usize}

def liveAddrs4 (ip : StackDriven.IpState R MB) : List Cidr4 := ip.host.v4.val.take ip.host.v4_len.val
def liveGateway4 (ip : StackDriven.IpState R MB) : U32 := ip.host.config.gateway4
def liveRoutes4 (ip : StackDriven.IpState R MB) : List routes.Route4 := ip.host.routes4.val.take ip.host.routes4_len.val
def liveRoutes6 (ip : StackDriven.IpState R MB) : List routes.Route6 := ip.host.routes6.val.take ip.host.routes6_len.val
/-- The routes of both families as they were set. -/
def liveTables (ip : StackDriven.IpState R MB) := (liveRoutes4 ip, liveRoutes6 ip)
/-- The routes in the order IP tries them. -/
def triedRoutes4 (ip : StackDriven.IpState R MB) : List routes.Route4 :=
  triedOrder (·.prefix_len) ip.host.default4.val (liveRoutes4 ip)
def triedRoutes6 (ip : StackDriven.IpState R MB) : List routes.Route6 :=
  triedOrder (·.prefix_len) ip.host.default6.val (liveRoutes6 ip)
theorem triedRoutes4_eq_nil {ip : StackDriven.IpState R MB} : triedRoutes4 ip = [] ↔ liveRoutes4 ip = [] := triedOrder_eq_nil
theorem triedRoutes6_eq_nil {ip : StackDriven.IpState R MB} : triedRoutes6 ip = [] ↔ liveRoutes6 ip = [] := triedOrder_eq_nil
theorem triedRoutes4_empty {ip : StackDriven.IpState R MB} : ip.host.routes4_len = 0#usize ↔ triedRoutes4 ip = [] := by
  rw [triedRoutes4_eq_nil, liveRoutes4, List.take_eq_nil_iff, UScalar.eq_equiv]
  have full : ip.host.routes4.val ≠ [] := List.ne_nil_of_length_pos (by rw [ip.host.routes4.property]; decide)
  exact (or_iff_left full).symm
theorem triedRoutes6_empty {ip : StackDriven.IpState R MB} : ip.host.routes6_len = 0#usize ↔ triedRoutes6 ip = [] := by
  rw [triedRoutes6_eq_nil, liveRoutes6, List.take_eq_nil_iff, UScalar.eq_equiv]
  have full : ip.host.routes6.val ≠ [] := List.ne_nil_of_length_pos (by rw [ip.host.routes6.property]; decide)
  exact (or_iff_left full).symm
def liveAddrs6 (ip : StackDriven.IpState R MB) : List Cidr6 := ip.host.v6.val.take ip.host.v6_len.val
/-- The IPv6 addresses held, and those configured. -/
def liveAddresses6 (ip : StackDriven.IpState R MB) : Addresses6 := ⟨liveAddrs6 ip, configuredCidrs ip.host.six⟩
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

theorem IpLiveBounds.of_ipInv {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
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

/-- A live address of the host is its own source, with `any_ip` on or off. -/
theorem own_source4_of_live {ip : StackDriven.IpState R MB} (hb : IpLiveBounds ip) {src : U32}
    (held : (liveAddrs4 ip).any (fun c => decide (c.address = src)) = true) :
    OwnSource4 (StackEffect.Tx.ipMem R MB) ip.host src :=
  .of_held _ _ ip.host.v4.to_slice ip.host.routes4.to_slice rfl
    (by simpa [Array.to_slice, Slice.length] using hb.v4Len) rfl _
    (by simpa only [Array.val_to_slice, liveAddrs4] using held)

/-- The next hop from any source, at either setting of `any_ip`: from an address the host
only takes in, itself and the host's networks are on-link. -/
theorem ip_next_hop4_live_taken_lookup {ip : StackDriven.IpState R MB} (hb : IpLiveBounds ip) (src dst : U32) (tos : U8) (now : U64) :
    ∃ (taken : Bool) (staticGateway : Option U32),
      v4.Host.any_ip_ours4 (StackEffect.Tx.ipMem R MB) ip.host src = ok taken ∧
      LongestPrefixRoute4 ((liveRoutes4 ip).map fun r => ⟨r.«prefix».bv, r.prefix_len.val, r.gateway.bv, r.expires_at.val⟩)
        dst.bv now.val (staticGateway.map UScalar.bv) ∧
      Host.next_hop4_for_at (StackEffect.Tx.ipMem R MB) ip.host src dst tos now =
        ok (if taken && takenDirect4 (liveAddrs4 ip) src dst then some dst
          else hop4WithStatic ip.host.config (liveAddrs4 ip) (redirOf ip.host) staticGateway src dst tos) := by
  have fits : ip.host.v4_len.val ≤ ip.host.v4.to_slice.length := by
    simpa [Array.to_slice, Slice.length] using hb.v4Len
  obtain ⟨taken, ours, _⟩ := IpLayerRoutes.any_ip_ours4_rfc (StackEffect.Tx.ipMem R MB) ip.host
    ip.host.v4.to_slice ip.host.routes4.to_slice rfl rfl fits src
  obtain ⟨sg, _, hlpm, hspec⟩ := next_hop4_for_at_static_taken_spec (StackEffect.Tx.ipMem R MB) ip.host
    ip.host.v4.to_slice ip.host.routes4.to_slice rfl fits rfl src dst tos now ours
  obtain ⟨res, hrun, heq⟩ := Library.ok_of_spec hspec
  refine ⟨taken, sg, ours, by simpa only [Array.val_to_slice, liveRoutes4] using hlpm, ?_⟩
  rw [hrun, heq]; simp only [Array.val_to_slice, liveAddrs4]
  rfl

/-- The longest live routes of the tables are those of the tables in the order tried. -/
theorem longest4_tried {ip : StackDriven.IpState R MB} {to_ : BitVec 32} {now : Nat} {gateway : Option (BitVec 32)}
    (best : LongestPrefixRoute4 ((liveRoutes4 ip).map toSpecRoute4) to_ now gateway) :
    LongestPrefixRoute4 ((triedRoutes4 ip).map toSpecRoute4) to_ now gateway :=
  longest4_same_rows (fun _ => mem_triedOrder.symm) best
theorem longest6_tried {ip : StackDriven.IpState R MB} {to_ : BitVec 128} {now : Nat} {gateway : Option (BitVec 128)}
    (best : LongestPrefixRoute6 ((liveRoutes6 ip).map toSpecRoute6) to_ now gateway) :
    LongestPrefixRoute6 ((triedRoutes6 ip).map toSpecRoute6) to_ now gateway :=
  longest6_same_rows (fun _ => mem_triedOrder.symm) best

theorem ip_next_hop4_live_lookup {ip : StackDriven.IpState R MB} (hb : IpLiveBounds ip) (src dst : U32) (tos : U8) (now : U64)
    (own : OwnSource4 (StackEffect.Tx.ipMem R MB) ip.host src) :
    ∃ staticGateway : Option U32,
      LongestPrefixRoute4 ((liveRoutes4 ip).map fun r => ⟨r.«prefix».bv, r.prefix_len.val, r.gateway.bv, r.expires_at.val⟩)
        dst.bv now.val (staticGateway.map UScalar.bv) ∧
      Host.next_hop4_for_at (StackEffect.Tx.ipMem R MB) ip.host src dst tos now =
        ok (hop4WithStatic ip.host.config (liveAddrs4 ip) (redirOf ip.host) staticGateway src dst tos) := by
  obtain ⟨sg, hlpm, hspec⟩ := next_hop4_for_at_static_spec (StackEffect.Tx.ipMem R MB) ip.host
    ip.host.v4.to_slice ip.host.routes4.to_slice rfl (by simpa [Array.to_slice, Slice.length] using hb.v4Len) rfl src dst tos now own
  obtain ⟨res, hrun, heq⟩ := Library.ok_of_spec hspec
  refine ⟨sg, by simpa only [Array.val_to_slice, liveRoutes4] using hlpm, ?_⟩
  rw [hrun, heq]; simp only [Array.val_to_slice, liveAddrs4]

theorem ip_next_hop6_live_lookup {ip : StackDriven.IpState R MB} (hb : IpLiveBounds ip) (dst : U128) (now : U64) :
    ∃ staticGateway : Option U128,
      LongestPrefixRoute6 ((liveRoutes6 ip).map fun r => ⟨r.«prefix».bv, r.prefix_len.val, r.gateway.bv, r.expires_at.val⟩)
        dst.bv now.val (staticGateway.map UScalar.bv) ∧
      Host.next_hop6_at (StackEffect.Tx.ipMem R MB) ip.host dst now =
        ok ((hop6Of (staticGateway.getD (liveGateway6 ip)) (liveAddresses6 ip) dst).map
          (fun gateway => .V6 (core.num.U128.to_be_bytes gateway))) := by
  obtain ⟨sg, hlpm, hspec⟩ := next_hop6_at_static_spec (StackEffect.Tx.ipMem R MB) ip.host
    ip.host.v6.to_slice ip.host.routes6.to_slice rfl (by simpa [Array.to_slice, Slice.length] using hb.v6Len) rfl dst now
  obtain ⟨res, hrun, heq⟩ := Library.ok_of_spec hspec
  refine ⟨sg, by simpa only [Array.val_to_slice, liveRoutes6] using hlpm, ?_⟩
  rw [hrun, heq]; simp only [Array.val_to_slice, liveAddresses6, liveAddrs6, liveGateway6]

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
    liveAddresses6 ip' = liveAddresses6 ip ∧ liveGateway6 ip' = liveGateway6 ip ∧
    ip'.host.icmp = ip.host.icmp ∧ IpConfigStable ip ip' ∧ IpLiveBounds ip' floor :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩,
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
    refine ⟨false, ip', hrun, by simp [applyIpRoutesCall, hrun]; rfl, ⟨rfl, rfl, rfl, rfl⟩,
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
        (if valid then ok (true, { ip.host with
          v4 := back s4', v4_len := i1, last4 := (0#u32, none), last4_until := core.num.U64.MAX })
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
      refine ⟨false, ip', by rw [hrun]; rfl, by simp [applyIpRoutesCall, hrun]; rfl, ⟨rfl, rfl, rfl, rfl⟩,
        ⟨hb.memLaws, hb.v4Len, hb.v6Len, hb.routes4Len, hb.routes6Len, hb.sixLen,
          hb.mtuGe, hb.mtuLe, hb.mtu6Ge, hb.mtu6Le, hb.icmpCountHalf⟩,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        fun hc => Bool.noConfusion hc, fun _ => htake,
        fun _ _ hV => by have hT := hV held hheldVal; rw [hvalid, ok.injEq] at hT; exact hT⟩
    | true =>
      let ip' : StackDriven.IpState R MB := { ip with host := { ip.host with
        v4 := back s4', v4_len := i1, last4 := (0#u32, none), last4_until := core.num.U64.MAX } }
      have href : (back s4').to_slice = s4' := Result.ok_injective (hback s4' hlen')
      have hv : (back s4').val = s4'.val := by simpa only [Array.val_to_slice] using congrArg Slice.val href
      have htake : liveAddrs4 ip' = liveAddrs4 ip ++ [cidr] := by
        change (back s4').val.take i1.val = liveAddrs4 ip ++ [cidr]; rw [hv, hval', hi1v']
        exact IpLayerSix.take_set_succ ip.host.v4.val ip.host.v4_len.val cidr (by simpa [Slice.length] using hlt)
      refine ⟨true, ip', by rw [hrun]; rfl, by simp [applyIpRoutesCall, hrun]; rfl, ⟨rfl, rfl, rfl, rfl⟩,
        ⟨hb.memLaws, by show i1.val ≤ 4; omega, hb.v6Len, hb.routes4Len, hb.routes6Len, hb.sixLen,
          hb.mtuGe, hb.mtuLe, hb.mtu6Ge, hb.mtu6Le, hb.icmpCountHalf⟩,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        fun _ => ⟨htake, by rw [htake, ← hheldVal]; exact (hvalidSpec.mp rfl).1⟩,
        fun hc => Bool.noConfusion hc, fun _ _ _ => rfl⟩

/-- 3. `.setRouter4 gw4` updates only `config.gateway4` and frames every other field. -/
theorem apply_setRouter4_exact {floor : Nat} {ip : StackDriven.IpState R MB} (hb : IpLiveBounds ip floor) (gw4 : U32) :
    let ip' : StackDriven.IpState R MB :=
      { ip with host := { ip.host with config := { ip.host.config with gateway4 := gw4 } } }
    applyIpRoutesCall ip (.setRouter4 gw4) = ok ip' ∧
    liveGateway4 ip' = gw4 ∧ liveAddrs4 ip' = liveAddrs4 ip ∧
    liveRoutes4 ip' = liveRoutes4 ip ∧ liveRoutes6 ip' = liveRoutes6 ip ∧
    liveAddresses6 ip' = liveAddresses6 ip ∧ liveGateway6 ip' = liveGateway6 ip ∧
    ip'.host.icmp = ip.host.icmp ∧ IpConfigStable ip ip' ∧ IpLiveBounds ip' floor :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩,
    ⟨hb.memLaws, hb.v4Len, hb.v6Len, hb.routes4Len, hb.routes6Len, hb.sixLen,
      hb.mtuGe, hb.mtuLe, hb.mtu6Ge, hb.mtu6Le, hb.icmpCountHalf⟩⟩

/-- 4. `.installRoutes routing` installs the ordered clipped prefixes of `routes4`
and `routes6`, framing `IpConfigStable`, `host.icmp`, addresses, gateways, and `six`. -/
theorem apply_installRoutes_exact {floor : Nat} {ip : StackDriven.IpState R MB} (hb : IpLiveBounds ip floor)
    (routing : fictionet_layer_ip.given.Routing) :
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
  refine ⟨ip', by simp [applyIpRoutesCall, ip', hinst], ⟨rfl, rfl, rfl, rfl⟩,
    ⟨hb.memLaws, hb.v4Len, hb.v6Len, by show c4.val ≤ 8; omega, by show c6.val ≤ 8; omega,
      hb.sixLen, hb.mtuGe, hb.mtuLe, hb.mtu6Ge, hb.mtu6Le, hb.icmpCountHalf⟩,
    hc4, hc6, by simp [ip', liveRoutes4, StackEffect.withRoutes6, StackEffect.withRoutes4, hp4],
    by simp [ip', liveRoutes6, StackEffect.withRoutes6, hp6],
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- 5. `.configured` clears `last4`, `last6`, `redirect4_set` and `redirect4_gw`, and
recomputes `payload_max`, while preserving the learned path MTUs, `IpConfigStable`, `host.icmp`, addresses, gateways, routes, and `six`. -/
theorem apply_configured_exact {floor : Nat} {ip : StackDriven.IpState R MB} (hb : IpLiveBounds ip floor) :
    ∃ ip',
      applyIpRoutesCall ip .configured = ok ip' ∧
      IpConfigStable ip ip' ∧ IpLiveBounds ip' floor ∧
      ip'.host.redirect4_set = false ∧ ip'.host.redirect4_gw = 0#u32 ∧
      ip'.host.has_pmtu4 = ip.host.has_pmtu4 ∧
      ip'.host.last4 = (0#u32, none) ∧ ip'.host.last6 = (0#u128, 0#u128, none) ∧
      ip'.host.pmtu4 = ip.host.pmtu4 ∧
      ip'.host.payload_max.1.val = ip.host.config.mtu.val - 20 ∧
      ip'.host.payload_max.2.val = min (IpLayerPmtu.hostMtu6 ip.host - 40) 65535 ∧
      ip'.host.icmp = ip.host.icmp ∧ ip'.host.config = ip.host.config ∧
      ip'.host.v4 = ip.host.v4 ∧ ip'.host.v4_len = ip.host.v4_len ∧
      ip'.host.v6 = ip.host.v6 ∧ ip'.host.v6_len = ip.host.v6_len ∧
      ip'.host.routes4 = ip.host.routes4 ∧ ip'.host.routes4_len = ip.host.routes4_len ∧
      ip'.host.routes6 = ip.host.routes6 ∧ ip'.host.routes6_len = ip.host.routes6_len ∧
      ip'.host.six = ip.host.six := by
  obtain ⟨p4, hp4, hp4v⟩ := Library.ok_of_spec (poll_payload_limits_at_most_65535 ip.host.config.mtu hb.mtuLe)
  obtain ⟨m6, hm6Call, hm6Val⟩ := IpLayerPmtu.host_mtu6_spec (StackEffect.Tx.ipMem R MB)
    (IpEffect.clearedHost ip.host)
  have hm6Hi : m6.val ≤ 65535 := by rw [hm6Val]; exact hb.mtu6Le
  obtain ⟨p6, hp6, hp6v⟩ := Library.ok_of_spec (poll_payload_limits_at_most_65535 m6 hm6Hi)
  let ip' : StackDriven.IpState R MB :=
    { ip with
      host := { IpEffect.clearedHost ip.host with payload_max := (p4.1, p6.2) }
      deferred_at := core.num.U64.MAX
      retry := none }
  have hrun : Ip.configured (StackEffect.Tx.ipMem R MB) ip = ok ip' :=
    IpEffect.configured_of_run (StackEffect.Tx.ipMem R MB) ip ip'
      (w := ⟨p4.1, p4.2, m6, p6.1, p6.2⟩) ⟨hp4, hm6Call, hp6, rfl⟩
  have hMtu6Same : IpLayerPmtu.hostMtu6 (IpEffect.clearedHost ip.host) = IpLayerPmtu.hostMtu6 ip.host := rfl
  refine ⟨ip', hrun, ⟨rfl, rfl, rfl, rfl⟩,
    ⟨hb.memLaws, hb.v4Len, hb.v6Len, hb.routes4Len, hb.routes6Len, hb.sixLen,
      hb.mtuGe, hb.mtuLe, hb.mtu6Ge, hb.mtu6Le, hb.icmpCountHalf⟩,
    rfl, rfl, rfl, rfl, rfl, rfl, hp4v.1, by have := hb.mtu6Le; rw [hp6v.2, hm6Val, hMtu6Same]; omega,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- 6. `.configure6 now addrs6 router6` configures the first eight addresses asked for and
`router6`. An address configured before keeps what the link reported of it, a new one starts
as not yet unique. IP then holds the addresses `installedSix` names, its router is
`gatewayOf`, `last6` is cleared, and of the owed messages those stay that the IPv6 recheck
keeps on the host as it is after, with static routes installed and `any_ip` on or off. -/
theorem apply_configure6_exact {floor : Nat} {ip : StackDriven.IpState R MB} (hb : IpLiveBounds ip floor)
    {fs : List StackBoundary.Frame} (howed : Owes (StackEffect.Tx.ipMem R MB) ip.host.icmp fs)
    (now : U64) (addrs6 : Slice Cidr6) (router6 : U128) :
    ∃ ip',
      applyIpRoutesCall ip (.configure6 now addrs6 router6) = ok ip' ∧
      IpConfigStable ip ip' ∧ IpLiveBounds ip' floor ∧
      ip'.host.six.len.val = min addrs6.length 8 ∧
      ip'.host.six.gateway = router6 ∧ ip'.host.six.router = ip.host.six.router ∧
      ip'.host.six.addresses.val.take ip'.host.six.len.val = addrs6.val.take ip'.host.six.len.val ∧
      ip'.host.six.assigned.val.take ip'.host.six.len.val =
        (addrs6.val.take ip'.host.six.len.val).map (fun c => (reportedSix ip.host.six c.address).1) ∧
      ip'.host.six.deprecated.val.take ip'.host.six.len.val =
        (addrs6.val.take ip'.host.six.len.val).map (fun c => (reportedSix ip.host.six c.address).2) ∧
      liveAddrs6 ip' = installedSix ip'.host.six (min 4 ip.host.address_limits.2.val) ∧
      liveGateway6 ip' = IpLayerSix.gatewayOf ip'.host.six ∧
      ip'.host.last6 = (0#u128, 0#u128, none) ∧
      liveAddrs4 ip' = liveAddrs4 ip ∧ liveGateway4 ip' = liveGateway4 ip ∧
      liveRoutes4 ip' = liveRoutes4 ip ∧ liveRoutes6 ip' = liveRoutes6 ip ∧
      Owes (StackEffect.Tx.ipMem R MB) ip'.host.icmp
        (IpLayerDropTo.nativeRechecked (StackEffect.Tx.ipMem R MB)
          { ip'.host with icmp := ip.host.icmp } .V6 (core.cmp.impls.OrdU64.max now ip.host.now) fs) := by
  obtain ⟨ip', post⟩ := configure6_answers (StackEffect.Tx.ipMem R MB) hb.memLaws ip now addrs6 router6
    hb.sixLen (places := ip.host.v6.to_slice) (routes := ip.host.routes6.to_slice) rfl rfl fs howed hb.icmpCountHalf
  have four : ip.host.v6.to_slice.length = 4 := by simp [Array.to_slice, Slice.length]
  rw [four] at post
  obtain ⟨run, same, kept, table, given_, router, -, ⟨held, read, installed⟩, room, halves, -, -, owes⟩ := post
  obtain rfl : ip'.host.v6.to_slice = held := Result.ok_injective read
  rw [Array.val_to_slice] at installed
  refine ⟨ip', run, ?_⟩
  generalize ip'.host.v6 = v6, ip'.host.v6_len = v6Len, ip'.host.icmp = ring, ip'.host.six = six at *
  subst same
  exact ⟨⟨rfl, rfl, rfl, rfl⟩,
    ⟨hb.memLaws, hb.v4Len, room.trans (Nat.min_le_left _ _), hb.routes4Len, hb.routes6Len,
      by show six.len.val ≤ 8; omega, hb.mtuGe, hb.mtuLe, hb.mtu6Ge, hb.mtu6Le,
      by show ring.count.val + ring.count.val ≤ _; rw [halves]; exact hb.icmpCountHalf⟩,
    kept, given_, router, table.addresses, table.assigned, table.deprecated, installed, rfl, rfl,
    rfl, rfl, rfl, rfl, owes⟩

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
    direct4 (hostOf c₁ e4 ⟨[], []⟩ [] []) src dst = direct4 (hostOf c₂ e4 ⟨[], []⟩ [] []) src dst := by
  simp only [direct4, connected4, sameNet4, broadcastTo4, hostOf, RfcFormIpReading.ipHostOf]

private def dummyCfg (gw4 : U32) : Config :=
  { gateway4 := gw4, gateway6 := 0#u128, hop_limit := 64#u8, mtu := 1500#usize,
    reassembly_timeout_ms := 60000#u64, loopback := false, any_ip := false,
    path_mtu_expiry_ms := (600000#u64, 300000#u64), ipv4_id_key := Array.repeat 32#usize 0#u8 }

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
    {routing : fictionet_layer_ip.given.Routing} (hRoutingLen : routing.routes4_len = 1#usize)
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
        (own_source4_of_live hb (by rw [hV4]; decide))
      have hsg : sg = none := by cases sg with | none => rfl | some _ => simp [LongestPrefixRoute4, liveRoutes4, hR4] at hlpm
      rw [hrun, hsg, hV4, hred0, hop4_indep_cfg, hgw0, ok.injEq]; decide
    · obtain ⟨sg, hlpm, hrun⟩ := ip_next_hop4_live_lookup hb oldCidr4.address dstRouted 0#u8 now
        (own_source4_of_live hb (by rw [hV4]; decide))
      have hsg : sg = none := by cases sg with | none => rfl | some _ => simp [LongestPrefixRoute4, liveRoutes4, hR4] at hlpm
      rw [hrun, hsg, hV4, hred0, hop4_indep_cfg, hgw0, ok.injEq]; decide
  · intro now hnowLt
    have hred5' : redirOf ip₅.host = none := by simp [redirOf, hred5]
    have hgw5' : ip₅.host.config.gateway4 = newGw4 := hgw5
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨sg, _, hrun⟩ := ip_next_hop4_live_lookup hb5 newCidr4.address dstOnLinkNew 0#u8 now
        (own_source4_of_live hb5 (by rw [hv5]; decide))
      rw [hrun, hv5, hred5', hop4_indep_cfg, hgw5', ok.injEq]
      have hdir : direct4 (hostOf (dummyCfg newGw4) [newCidr4] ⟨[], []⟩ [] []) (natBytes 4 newCidr4.address.val) (natBytes 4 dstOnLinkNew.val) = true := by decide
      simp [hop4WithStatic, hdir]
    · obtain ⟨sg, hlpm, hrun⟩ := ip_next_hop4_live_lookup hb5 newCidr4.address dstOffLink 0#u8 now
        (own_source4_of_live hb5 (by rw [hv5]; decide))
      have hsg : sg = none := by
        cases sg with | none => rfl | some g =>
          rw [hr4Live5] at hlpm; simp only [LongestPrefixRoute4, List.map_cons, List.map_nil, List.mem_singleton] at hlpm
          obtain ⟨r, hr, hmatch, _, _⟩ := hlpm; subst hr; exact absurd hmatch.2.2.2 (by decide)
      rw [hrun, hsg, hv5, hred5', hop4_indep_cfg, hgw5', ok.injEq]; decide
    · obtain ⟨sg, hlpm, hrun⟩ := ip_next_hop4_live_lookup hb5 newCidr4.address dstRouted 0#u8 now
        (own_source4_of_live hb5 (by rw [hv5]; decide))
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
#print axioms ip_next_hop4_live_taken_lookup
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
