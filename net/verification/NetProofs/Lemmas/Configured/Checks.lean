import NetProofs.Lemmas.Configured.Defs
import NetProofs.Lemmas.Configured.StartState
import IpLayer.Effect.Build

/-! # The checks `Ip::build` makes, on `net`'s configuration

On `Config::new(mtu)` with any loopback flag and gateways, the stack's
limits, and an MTU from 576 to 1500 (at least 1280 when there are IPv6
addresses), every check `Ip::build` makes before adding addresses passes. -/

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
  have hhi : mtu.val ≤ 1500 := by
    have hm : fictionet_layer_ip.icmp.MESSAGE_MAX.val = 1500 := by
      unfold fictionet_layer_ip.icmp.MESSAGE_MAX
      rfl
    omega
  obtain ⟨half64, hhalf64, hhalf64v⟩ := ok_of_spec
    (U64.div_spec (x := core.num.U64.MAX) (y := 2#u64) (by decide +revert))
  obtain ⟨halfU, hhalfU, hhalfUv⟩ := ok_of_spec
    (Usize.div_spec (x := core.num.Usize.MAX) (y := 2#usize) (by decide +revert))
  have hmaxU : core.num.Usize.MAX.val = Usize.max := by
    unfold core.num.Usize.MAX
    simp only [UScalar.ofNatCore_val_eq]
  have hhalfU2 : 2 ≤ halfU.val := by
    have := Usize.cMax_bound
    have h2v : (2#usize : Usize).val = 2 := rfl
    rw [hhalfUv, hmaxU, h2v]
    scalar_tac
  have hlength : fictionet_layer_ip.LENGTH_MAX.val = 65535 := by
    rw [IpEffect.LENGTH_MAX_eq]
    rfl
  have hdm : lay.data_max.val = 8984 := by
    obtain ⟨_, layRun⟩ := (IpEffect.layout_effect _ _).mp hlay
    rw [layRun.data_max_val]
    have hcap : (IpEffect.cappedDataMax NetTopCore.stackIpLimits).val = 8984 := by
      unfold IpEffect.cappedDataMax NetTopCore.stackIpLimits
      rw [IpEffect.reasm_DATA_MAX_eq]
      simp only [show ¬ (8984#usize > 65472#usize) by decide +revert, ↓reduceIte]
      rfl
    rw [hcap]
  obtain ⟨sum_dm, hsum_dm, hsum_dmv⟩ := ok_of_spec
    (Usize.add_spec (x := lay.data_max) (y := 20#usize) (by scalar_tac))
  exact ⟨{ halfU64 := half64, halfUsize := halfU, dataPlusHdr := sum_dm },
    { halfU64Call := hhalf64
      hopPos := by show (64#u8 : U8) ≠ 0#u8; decide
      timeoutPos := by show (60000#u64 : U64) ≠ 0#u64; decide
      timeoutBound := by
        show (60000#u64 : U64).val ≤ half64.val
        have hmax64 : core.num.U64.MAX.val = 18446744073709551615 := by decide +revert
        have h2_64 : (2#u64 : U64).val = 2 := rfl
        have h60 : (60000#u64 : U64).val = 60000 := rfl
        rw [hhalf64v, hmax64, h2_64, h60]
        omega
      expiry4Lo := by
        show fictionet_layer_ip.PATH_MTU_EXPIRY_MS.val ≤ fictionet_layer_ip.PATH_MTU_EXPIRY_MS.val
        exact Nat.le_refl _
      expiry6Lo := by
        show fictionet_layer_ip.PATH_MTU_EXPIRY_MIN6_MS.val ≤ fictionet_layer_ip.PATH_MTU_EXPIRY_MS.val
        unfold fictionet_layer_ip.PATH_MTU_EXPIRY_MIN6_MS fictionet_layer_ip.PATH_MTU_EXPIRY_MS
        decide
      mtuLo := by
        show (IpEffect.buildMinMtu addrs6).val ≤ mtu.val
        rw [IpEffect.buildMinMtu_val]
        by_cases he : addrs6.val = []
        · rw [ite_eq_left he]
          exact hlo
        · rw [ite_eq_right he]
          exact six he
      mtuHi := by
        show mtu.val ≤ fictionet_layer_ip.LENGTH_MAX.val
        omega
      halfUsizeCall := hhalfU
      messagesPos := by show (2#usize : Usize) ≠ 0#usize; decide
      messagesBound := by
        show (2#usize : Usize).val ≤ halfU.val
        exact hhalfU2
      msgBytesLo := by
        show mtu.val ≤ (1500#usize : Usize).val
        exact hhi
      msgBytesHi := by
        show (1500#usize : Usize).val ≤ fictionet_layer_ip.LENGTH_MAX.val
        rw [hlength]
        decide
      layoutCall := hlay
      dataPlusHdrCall := by rw [IpEffect.v4_HEADER_eq]; exact hsum_dm
      slotsPos := by show (4#usize : Usize) ≠ 0#usize; decide
      dataFits := by
        show (IpEffect.buildEmtuR mtu).val ≤ sum_dm.val
        rw [IpEffect.buildEmtuR_val, hsum_dmv, hdm]
        have h20 : (20#usize : Usize).val = 20 := rfl
        rw [h20]
        omega
      notAnyIp := rfl }⟩

end NetConfigured
