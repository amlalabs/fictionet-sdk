import NetProofs.Lemmas.Configured.Defs
import Ip.Spec.WireSpec
import NetProofs.Lemmas.Configured.StartState
import IpLayer.Effect.Build

/-! # The checks `Ip::build` makes, on `net`'s configuration

On `Config::new(mtu)` with any loopback flag and gateways, the limits
read back from the accepted startup and the existing MTU validity facts
are the inputs to the checks `Ip::build` makes before adding addresses. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace NetConfigured

private theorem ok_of_spec {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

theorem build_checks {R MB mtu : Usize} (loopback : Bool) (gateway4 : U32) (gateway6 : U128)
    (addrs6 : Slice Cidr6) {lay : memory.Layout} {limits : memory.Limits}
    {medium : fictionet_layer_link.Medium} {address : Std.Array U8 6#usize}
    {sources : fictionet_layer_link.Sources} {st₀ : fictionet_stack.Stack R MB}
    {ip0 : StackEffect.StackIp R MB}
    (mtuLo : FictionetSpec.Ip.ipv4MinReassembly ≤ mtu.val)
    (six : addrs6.val ≠ [] → 1280 ≤ mtu.val)
    (start : StartIp medium address mtu loopback sources st₀ ip0 limits)
    (hlay : memory.layout limits = ok lay) :
    ∃ w, IpEffect.BuildChecksOk (stackIpConfigWith mtu loopback gateway4 gateway6)
      limits addrs6 lay w := by
  have hlo : 576 ≤ mtu.val := by
    unfold FictionetSpec.Ip.ipv4MinReassembly at mtuLo
    exact mtuLo
  have valid : memory.limits_valid limits (stackIpConfigWith mtu loopback gateway4 gateway6).mtu = ok true := by
    cases IpEffect.ip_new_to_run _ _ _ _ _ start.new with
    | created valid => exact valid
  obtain ⟨half64, hhalf64, hhalf64v⟩ := ok_of_spec
    (U64.div_spec (x := core.num.U64.MAX) (y := 2#u64) (by decide +revert))
  obtain ⟨layout, halfUsize, dataPlusHdr, checks⟩ :=
    IpEffect.buildChecks_of_limits_valid (config := stackIpConfigWith mtu loopback gateway4 gateway6)
      (addrs6 := addrs6) valid hhalf64
      (by show (64#u8 : U8) ≠ 0#u8; decide)
      (by show (60000#u64 : U64) ≠ 0#u64; decide)
      (by
        show (60000#u64 : U64).val ≤ half64.val
        have hmax64 : core.num.U64.MAX.val = 18446744073709551615 := by decide +revert
        have h2_64 : (2#u64 : U64).val = 2 := rfl
        have h60 : (60000#u64 : U64).val = 60000 := rfl
        rw [hhalf64v, hmax64, h2_64, h60]
        omega)
      (by
        show fictionet_layer_ip.PATH_MTU_EXPIRY_MS.val ≤ fictionet_layer_ip.PATH_MTU_EXPIRY_MS.val
        exact Nat.le_refl _)
      (by
        show fictionet_layer_ip.PATH_MTU_EXPIRY_MIN6_MS.val ≤ fictionet_layer_ip.PATH_MTU_EXPIRY_MS.val
        unfold fictionet_layer_ip.PATH_MTU_EXPIRY_MIN6_MS fictionet_layer_ip.PATH_MTU_EXPIRY_MS
        decide)
      (by
        show (IpEffect.buildMinMtu addrs6).val ≤ mtu.val
        rw [IpEffect.buildMinMtu_val]
        by_cases he : addrs6.val = []
        · rw [ite_eq_left he]
          exact hlo
        · rw [ite_eq_right he]
          exact six he)
      rfl
  have layoutEq : layout = lay := Result.ok_injective (checks.layoutCall.symm.trans hlay)
  subst layout
  exact ⟨{ halfU64 := half64, halfUsize, dataPlusHdr }, checks⟩

end NetConfigured
