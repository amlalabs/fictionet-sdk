import IpLayer.Inv.IpInv
import IpLayer.Effect.PayloadMax6
import IpLayer.Lemmas.Host.IsDirect4Loop
import IpLayer.Lemmas.Queue.SlotPush
import IpLayer.Top.Rfc.IpRelCore
import FictionetLayerIp.Groups.Ip_max_sizes6

/-! # Bridge I3: IP's size reads return

The stack reads IP's sizes outside `Takes`/`Layer`/the API: `Stack::udp_max_sizes` calls
`Ip::max_sizes4` and `Ip::max_sizes6`, and `Stack::path_mtu` adds the header to
`Host::payload_max4` / `Host::payload_max6` (`stack/src/lib.rs`). None changes IP's state. From a
state IP's relation holds of (`IpInv`, so `IpRelCore`), each returns, and the payload ceilings leave
room for the header in a `u32`: `payload_max4 + 20 ≤ 65535` and `payload_max6 + 40 ≤ 65575`.

Native run on d658cdf29b+ (`layers/ip/tests/suite/far_clock.rs` probe, server 3): MTUs 576, 1280,
1500, 9000, 65535, destinations 0, a neighbour and all ones: every read returns, the largest
`payload_max4` 65515 and `payload_max6` 65495. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerSend IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerDriven

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

section Inv

variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}
  {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State}

/-- `Host.payload_max4` returns, at most the configured MTU less the 20-octet header. -/
theorem payload_max4_returns (hinv : IpInv mem c e4 e6 g4 g6 s q) (d : U32) :
    ∃ r, Host.payload_max4 mem s.host d = ok r ∧ r.val + 20 ≤ 65535 := by
  obtain ⟨_, hhi⟩ := IpLayerHost.hostOf_mtu4_ge_576 hinv.cfgOk
  obtain ⟨entries, view, _, _⟩ := hinv.pmtu4
  obtain ⟨r, hr, _⟩ := IpLayerPmtu.payload_max4_native mem s.host entries view d
  have hle := IpLayerPmtu.payload_max4_le hr
  have hp := hinv.pmax.payload4
  have hlo := (IpLayerHost.hostOf_mtu4_ge_576 hinv.cfgOk).1
  exact ⟨r, hr, by omega⟩

/-- `Host.payload_max6` returns, at most 65535. -/
theorem payload_max6_returns (hinv : IpInv mem c e4 e6 g4 g6 s q) (d : U128) :
    ∃ r, Host.payload_max6 mem s.host d = ok r ∧ r.val + 40 ≤ 65575 := by
  obtain ⟨entries, view, _, _, _⟩ := hinv.pmtu
  obtain ⟨r, hr, hv⟩ := IpLayerPmtu.payload_max6_native mem s.host entries view d
  have hp := hinv.pmax.payload6
  refine ⟨r, hr, ?_⟩
  have hle : r.val ≤ s.host.payload_max.2.val := by
    rw [hv]; split
    · exact Nat.min_le_right _ _
    · exact le_rfl
  omega

/-- `Ip.max_sizes4` (RFC 1122 3.4 `GET_MAXSIZES`) returns on every query. -/
theorem max_sizes4_returns (hinv : IpInv mem c e4 e6 g4 g6 s q) (now : U64) (qy : U32 × U32 × U8) :
    ∃ x, Ip.max_sizes4 mem s now qy = ok x := by
  obtain ⟨hlo, hhi⟩ := IpLayerHost.hostOf_mtu4_ge_576 hinv.cfgOk
  have hcfg := hinv.cfgEq
  obtain ⟨entries, view, _, _⟩ := hinv.pmtu4
  obtain ⟨x, hx, _⟩ := IpLayerPmtu.max_sizes4_native mem s now qy
    (by rw [hcfg]; exact hlo) (by rw [hcfg]; exact hhi) (by rw [hcfg]; exact hinv.pmax.payload4)
    entries view
  exact ⟨x, hx⟩

/-- `Ip.max_sizes6` returns for every destination, its send size the `payload_max6` read. -/
theorem max_sizes6_returns (hinv : IpInv mem c e4 e6 g4 g6 s q) (d : U128) :
    ∃ recv r, Ip.max_sizes6 mem s d = ok (recv, r) ∧ Host.payload_max6 mem s.host d = ok r := by
  obtain ⟨pay, hpay, _⟩ := payload_max6_returns hinv d
  have hdata : s.reasm.data_max.val ≤ U32.max := by
    have := hinv.reasm.wf.dataMaxBound
    have hm : U32.max = 2 ^ 32 - 1 := by simp [U32.max, U32.numBits]
    omega
  obtain ⟨hln, _⟩ := IpLayerQueue.length_u32_ok s.reasm.data_max hdata
  unfold Ip.max_sizes6
  rcases hp : s.host.payload_max with ⟨v4, link⟩
  simp only [Std.uncurry_apply_pair]
  rw [hln, bind_ok]
  let reasm := UScalar.cast .U32 s.reasm.data_max
  let recv0 := if reasm > link then reasm else link
  have hrecv0 : (if reasm > link then ok reasm else ok link) = ok recv0 := by
    by_cases h : reasm > link <;> simp [recv0, h]
  rw [hrecv0, bind_ok, lift, bind_ok]
  let cap := UScalar.cast .U32 LENGTH_MAX
  let recv1 := if recv0 > cap then cap else recv0
  have hrecv1 : (if recv0 > cap then ok cap else ok recv0) = ok recv1 := by
    by_cases h : recv0 > cap <;> simp [recv1, h]
  rw [hrecv1, bind_ok, hpay, bind_ok]
  exact ⟨recv1, pay, rfl, rfl⟩

end Inv

/-! ## From IP's relation -/

section Rel

variable (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
  (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
  {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {l : List Whole.Ev} {h : List IpEv}

/-- **Bridge I3.** From a state related by `IpRelCore`, the four size reads the stack makes
return, and the payload ceilings leave room for their header in a `u32`. -/
theorem ip_reads_return (hrel : IpRelCore mem c e4 e6 g4 g6 s l h) :
    (∀ now qy, ∃ x, Ip.max_sizes4 mem s now qy = ok x) ∧
    (∀ d, ∃ x, Ip.max_sizes6 mem s d = ok x) ∧
    (∀ d, ∃ r, Host.payload_max4 mem s.host d = ok r ∧ r.val + 20 ≤ 65535) ∧
    (∀ d, ∃ r, Host.payload_max6 mem s.host d = ok r ∧ r.val + 40 ≤ 65575) := by
  obtain ⟨q, hrq⟩ := hrel
  have hinv := hrq.inv
  refine ⟨fun now qy => max_sizes4_returns hinv now qy, fun d => ?_, payload_max4_returns hinv,
    payload_max6_returns hinv⟩
  obtain ⟨recv, r, hx, _⟩ := max_sizes6_returns hinv d
  exact ⟨(recv, r), hx⟩

end Rel

end IpLayerDriven
