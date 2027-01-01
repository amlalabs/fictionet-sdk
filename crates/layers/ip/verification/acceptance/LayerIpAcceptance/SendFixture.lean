import IpLayer.Lemmas.Host.StaticRouteSelection
import IpLayer.Lemmas.Queue.Front
import IpLayer.Step.Build
import IpLayer.Effect.HeaderTo
import IpLayer.Effect.Host.HeaderFor
import LayerIpAcceptance.HostFixture
import IpLayer.Effect.Constants

/-! # Shared IPv4 send fixture for IP layer acceptance

Concrete IPv4 UDP send request (`192.0.2.1 -> 192.0.2.2`, 8-byte payload),
28-byte output buffer, and `Layer.header` witness shared by `ip_meets_rfc`
and `ipv4_send_current_path_rfc`. -/

open Aeneas Aeneas.Std Result fictionet_layer_ip

namespace IpLayerAcceptance

def fixtureSource := Std.Array.make 4#usize [192#u8, 0#u8, 2#u8, 1#u8]
def fixtureDestination := Std.Array.make 4#usize [192#u8, 0#u8, 2#u8, 2#u8]
def fixtureHeader : fictionet_core.layer.Header (fictionet_interface_packets.Frame U32) :=
  ⟨20#usize, ⟨.V4 (core.num.U32.to_be_bytes 3221225986#u32), 28#u32, 0#u8⟩, 0#usize⟩

/-- Concrete IPv4 UDP send request: `192.0.2.1 -> 192.0.2.2`, 8-byte payload. -/
def testRq : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading :=
  { source := .V4 fixtureSource
    destination := .V4 fixtureDestination
    protocol := 17#u8
    tos := 0#u8
    hop_limit := none
    df_mode := .Dont
    options := .NONE
    payload := 8#u32
    receiver_limit := none
    initializing := false }

/-- Concrete 28-byte all-zero output buffer (`20 + 8`). -/
def zeroBuf : Slice U8 :=
  Slice.from (List.replicate 28 0#u8) (by simp only [List.length_replicate]; scalar_tac)

theorem testRq_header
    (s₀ : Ip Unit (Slice Cidr4) (Slice Cidr6) (Slice routes.Route4) (Slice routes.Route6)
      (Slice reasm.Slot) (Slice U8) (Slice icmp.Message) (Slice U8) (Slice PathMtu4) (Slice Pmtu6))
    (start : Ip.build testMem hostCfg hostLimits hostArenas hostAddrs4 hostAddrs6 emptyG4 emptyG6 =
      ok (some s₀)) :
    Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.header testMem s₀ testRq =
      ok (.Now fixtureHeader, s₀) := by
  obtain ⟨_, _, built⟩ := IpLayerBuild.ip_build_spec testMem testMem_laws hostCfg hostLimits
    hostArenas hostAddrs4 hostAddrs6 emptyG4 emptyG6 s₀ start
  have hinv0 := built.inv
  obtain ⟨s4, hs4, hs4le, hs4eq⟩ := hinv0.addr4
  have hs4_eq : s4 = s₀.host.v4 := by simpa [testMem, idAsRef] using hs4.symm
  subst hs4_eq
  have htake4 : s₀.host.v4.val.take s₀.host.v4_len.val = [hostV4] := by
    simpa [hostAddrs4, slOf, Slice.from_val] using hs4eq
  have hsrc : core.num.U32.from_be_bytes fixtureSource = 3221225985#u32 := by
    apply UScalar.eq_of_val_eq
    rw [IpLayerWire.u32_from_be_bytes_val]; decide
  have hdst : core.num.U32.from_be_bytes fixtureDestination = 3221225986#u32 := by
    apply UScalar.eq_of_val_eq
    rw [IpLayerWire.u32_from_be_bytes_val]; decide
  have hholds : Host.holds4 testMem s₀.host 3221225985#u32 = ok true := by
    have h := IpLayerHost.holds4_spec testMem s₀.host s₀.host.v4 rfl hs4le 3221225985#u32
    obtain ⟨b, hb, hbv⟩ := IpLayerWire.ok_of_spec h
    rw [hb, hbv, htake4]; congr 1
  have hdir4 : FictionetSpec.Ip.Host.direct4 (IpLayerHost.hostOf hostCfg [hostV4] ⟨[], [], []⟩ [] [])
      (FictionetSpec.Ip.natBytes 4 (3221225985#u32).val)
      (FictionetSpec.Ip.natBytes 4 (3221225986#u32).val) = true := by decide
  have hnhop : Host.next_hop4_for_at testMem s₀.host 3221225985#u32 3221225986#u32 0#u8 s₀.host.now =
      ok (some 3221225986#u32) := by
    have h := IpLayerHost.next_hop4_for_at_spec testMem s₀.host s₀.host.v4 rfl hs4le hinv0.routes4Empty
      (by rw [hinv0.cfgEq, hs4eq]; exact hinv0.redirect_routed)
      3221225985#u32 3221225986#u32 0#u8 s₀.host.now
      (hinv0.own_source4 _)
    obtain ⟨r, hr, hrv⟩ := IpLayerWire.ok_of_spec h
    rw [hr, hrv, hinv0.cfgEq, htake4]
    have hhop : IpLayerHost.hop4For hostCfg [hostV4] (IpLayerHost.redirOf s₀.host) 3221225985#u32 3221225986#u32 0#u8 =
        some 3221225986#u32 := by
      unfold IpLayerHost.hop4For; rw [hdir4]; rfl
    rw [hhop]
  have hlen : fictionet_interface_datagrams.length v4.HEADER = ok 20#u32 := by
    have hv : v4.HEADER = 20#usize := IpEffect.v4_HEADER_eq
    have hok := IpLayerQueue.length_u32_ok 20#usize (by scalar_tac)
    have hcast : UScalar.cast UScalarTy.U32 20#usize = 20#u32 :=
      UScalar.eq_of_val_eq (by rw [hok.2]; rfl)
    rw [hv, ← hcast]; exact hok.1
  have hadd : (20#u32 : U32) + 8#u32 = ok 28#u32 := by
    have h : (20#u32 : U32) + 8#u32 ⦃ x => x = 28#u32 ⦄ := by
      step as ⟨x, hx⟩; exact UScalar.eq_of_val_eq (by rw [hx]; rfl)
    obtain ⟨x, hx, rfl⟩ := IpLayerWire.ok_of_spec h; exact hx
  have hs24 : (3221225985#u32 : U32) >>> 24#i32 = ok 192#u32 := by
    have h : (3221225985#u32 : U32) >>> 24#i32 ⦃ x => x = 192#u32 ⦄ := by
      step as ⟨x, hx, _⟩; exact UScalar.eq_of_val_eq (by rw [hx, Nat.shiftRight_eq_div_pow]; rfl)
    obtain ⟨x, hx, rfl⟩ := IpLayerWire.ok_of_spec h; exact hx
  have hd24 : (3221225986#u32 : U32) >>> 24#i32 = ok 192#u32 := by
    have h : (3221225986#u32 : U32) >>> 24#i32 ⦃ x => x = 192#u32 ⦄ := by
      step as ⟨x, hx, _⟩; exact UScalar.eq_of_val_eq (by rw [hx, Nat.shiftRight_eq_div_pow]; rfl)
    obtain ⟨x, hx, rfl⟩ := IpLayerWire.ok_of_spec h; exact hx
  have hv4h : v4.HEADER = 20#usize := IpEffect.v4_HEADER_eq
  obtain ⟨entries, pmtuView, _, pmtuFloor, -⟩ := hinv0.pmtu4
  obtain ⟨pmax4, cap, capValue⟩ := IpLayerPmtu.payload_max4_native testMem s₀.host entries pmtuView 3221225986#u32
  have hpay_ok : ¬ (8#u32 > pmax4) := by
    have hp1 := hinv0.pmax.1
    change s₀.host.payload_max.1.val = 1280 - 20 at hp1
    change ¬ pmax4.val < 8
    rw [capValue, hp1]
    split
    · rename_i live
      have floor := IpLayerPmtu.pathSlot4_floor entries _ 3221225986#u32 (fun row hmem hne => (pmtuFloor row hmem hne).1) live.1
      rw [show s₀.host.config.mtu.val = 1280 from by rw [hinv0.cfgEq]; rfl] at floor
      omega
    · omega
  have hlast4_nh : ∀ nh, s₀.host.last4 = (3221225986#u32, some nh) → nh = 3221225986#u32 := by
    intro nh hlast
    have hinv_l4 := (hinv0.last4 3221225986#u32 nh hlast).2 3221225985#u32 0#u8 (by decide)
      (by simp [hostAddrs4, slOf, Slice.from_val, hostV4])
    have hhop0 : IpLayerHost.hop4For hostCfg hostAddrs4.val none 3221225985#u32 3221225986#u32 0#u8 =
        some 3221225986#u32 := by
      unfold IpLayerHost.hop4For
      have : hostAddrs4.val = [hostV4] := by simp [hostAddrs4, slOf, Slice.from_val]
      rw [this, hdir4]; rfl
    rw [hhop0, Option.some.injEq] at hinv_l4
    exact hinv_l4.symm
  have h64 : (64#u8 : U8) ≠ 0#u8 := by decide
  have h192 : (192#u32 : U32) ≠ 0#u32 := by decide
  have h192_127 : (192#u32 : U32) ≠ 127#u32 := by decide
  have cap' : Host.payload_max4 testMem s₀.host (core.num.U32.from_be_bytes fixtureDestination) = ok pmax4 := by
    rw [hdst]
    exact cap
  have httl : IpEffect.ttl4 s₀.host testRq ≠ 0#u8 := by
    unfold IpEffect.ttl4
    rw [hinv0.cfgEq]
    exact h64
  have hop : IpEffect.Hop4 testMem s₀.host 192#u32 (core.num.U32.from_be_bytes fixtureSource)
      (core.num.U32.from_be_bytes fixtureDestination) testRq.tos (some 3221225986#u32) := by
    rw [hsrc, hdst]
    cases hl4 : s₀.host.last4 with
    | mk ldst lopt =>
      cases lopt with
      | none => exact .lookup (.inr (by simp only [IpEffect.cachedHop4, hl4])) hnhop
      | some nh =>
        by_cases hdeq : ldst = 3221225986#u32
        · subst hdeq
          have hnh_eq := hlast4_nh nh hl4
          subst hnh_eq
          exact .cached h192 (by simp only [IpEffect.cachedHop4, hl4, ↓reduceIte])
        · exact .lookup (.inr (by simp only [IpEffect.cachedHop4, hl4, hdeq, ↓reduceIte])) hnhop
  have header : header_to testRq v4.HEADER pmax4 (some (.V4 (core.num.U32.to_be_bytes 3221225986#u32))) =
      ok (.Now fixtureHeader) := by
    unfold fixtureHeader
    rw [← hv4h]
    exact (IpEffect.header_to_effect _ _ _ _ _).mpr (.now hpay_ok hlen hadd)
  have route : IpEffect.Route4 testMem s₀.host testRq 192#u32 (core.num.U32.from_be_bytes fixtureSource)
      (core.num.U32.from_be_bytes fixtureDestination) (.Now fixtureHeader) :=
    .routed (by rw [hdst]; exact hd24) h192 h192_127 hop (.some (IpLayerWire.addrOf_v4 _).1)
      (IpEffect.header4_now testMem cap' header)
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.header
  rw [(IpEffect.header_for_effect testMem _ _ _).mpr
    (.held (d := fixtureDestination) (s := fixtureSource) rfl rfl httl (by rw [hsrc]; exact hs24) h192
      (by rw [hsrc]; exact hholds) route), bind_ok]

end IpLayerAcceptance
