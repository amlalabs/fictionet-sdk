import RfcFormTcpRowPlaces
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseAbort

section main
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : RowPlaces} {key : Std.Array U8 32#usize}

/-! # TcpLayerTopCloseAbort: call_abort with the records, in every state -/

/-- `TsClockOk` for `tcpLocalConfigOf` (`clock := { ticks := id, offset := 0 }`, `tolPpm := 0`)
from the per-ms `bytesSent` bound in `RowMatchesInc.ts_sync`. -/
theorem tsClockOk_of_ts_sync (receiveBytes : Usize) (key : Std.Array U8 32#usize)
    (p : List Event)
    (hstep : ∀ t, bytesSent p t - (if t = 0 then 0 else bytesSent p (t - 1)) < 2147483648) :
    TsClockOk (tcpLocalConfigOf receiveBytes deviceMtu key).clock 0 (bytesSent p) mslMs := by
  have hstep_le : ∀ t1 t2, t1 ≤ t2 →
      bytesSent p t2 - bytesSent p t1 < (t2 - t1 + 1) * 2 ^ 31 := by
    intro t1 t2 hle
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    induction d with
    | zero => simp
    | succ d ih =>
      have h1 := hstep (t1 + d + 1)
      have h2 : t1 + d + 1 ≠ 0 := by omega
      simp only [h2, ↓reduceIte, Nat.add_sub_cancel] at h1
      have h3 : (t1 + (d + 1)) = (t1 + d) + 1 := by omega
      rw [h3]
      have h4 : bytesSent p (t1 + d + 1) - bytesSent p t1 ≤
          (bytesSent p (t1 + d + 1) - bytesSent p (t1 + d)) +
          (bytesSent p (t1 + d) - bytesSent p t1) := by omega
      have h5 : t1 + d - t1 = d := by omega
      have h6 : t1 + d + 1 - t1 = d + 1 := by omega
      rw [h5] at ih; rw [h6]
      have hpow : (2 : Nat) ^ 31 = 2147483648 := by decide
      omega
  refine ⟨⟨by decide, 1, 1, by decide, by decide, by decide, by decide,
      fun t1 t2 _ => by dsimp only [tcpLocalConfigOf, id]; omega⟩,
    fun t1 t2 h => h,
    fun t1 t2 _ => by dsimp only [tcpLocalConfigOf, id]; omega,
    by have h0 := hstep 0; simp only [↓reduceIte, Nat.sub_zero] at h0; exact h0,
    fun t1 t2 h => by dsimp only [tcpLocalConfigOf, id]; exact hstep_le t1 t2 h,
    fun t1 t2 _ hmsl => by dsimp only [tcpLocalConfigOf, id, mslMs] at hmsl ⊢; omega⟩

/-- A device MTU in the relation's range (`ClockInv.device_mtu_range`) carries
32 octets for IPv4; for IPv6 it does from an MTU of 72 on. -/
theorem tcpDeviceMms_ge_32_of_range (v : IpVersion)
    (range : deviceMtu = 0#u32 ∨ (68 ≤ deviceMtu.val ∧ deviceMtu.val ≤ 65535))
    (v6 : v = .v6 → deviceMtu = 0#u32 ∨ 72 ≤ deviceMtu.val) :
    32 ≤ tcpDeviceMms v deviceMtu.val := by
  have zero : deviceMtu = 0#u32 → deviceMtu.val = 0 := fun h => by rw [h]; rfl
  cases v
  · simp only [tcpDeviceMms]
    split
    · omega
    · rcases range with r | r
      · exact absurd (zero r) ‹_›
      · omega
  · have w := v6 rfl
    simp only [tcpDeviceMms]
    split
    · omega
    · rcases w with r | r
      · exact absurd (zero r) ‹_›
      · omega

/-- The path limit stays at least 32 when the device carries 32 octets (a
device MTU of 0 or at least 52 for IPv4, 72 for IPv6) and every path MTU event
of the log leaves room for the fixed header and the timestamp option
(`RowMatchesInc.path_room`). -/
theorem pathLimit_ge_32_of_room (receiveBytes : Usize) (key : Std.Array U8 32#usize)
    (net : Network) (p : List Event)
    (hdev : 32 ≤ tcpDeviceMms net.version deviceMtu.val)
    (hroom : ∀ e ∈ p, ∀ t n, (e = .pathMtuReduced t n ∨ e = .pathMtuConfirmed t n) →
      fixedHeaderLen + 12 ≤ n) :
    32 ≤ pathLimit ((tcpLocalConfigOf receiveBytes deviceMtu key).pathVersion net.version) p := by
  have h0 : 32 ≤ ((tcpLocalConfigOf receiveBytes deviceMtu key).pathVersion net.version).initialPathLimit := by
    have h := tcpLocalConfigOf_path_limits receiveBytes deviceMtu key
    revert hdev
    cases net.version
    · have h1 := h.1; simp only [pathLimit, List.foldl_nil] at h1; omega
    · have h1 := h.2; simp only [pathLimit, List.foldl_nil] at h1; omega
  unfold pathLimit
  suffices hs : ∀ (xs : List Event) acc, 32 ≤ acc → (∀ e ∈ xs, ∀ t n,
      (e = .pathMtuReduced t n ∨ e = .pathMtuConfirmed t n) → fixedHeaderLen + 12 ≤ n) →
      32 ≤ xs.foldl (fun limit e => match e with
        | .pathMtuReduced _ n => min limit n
        | .pathMtuConfirmed _ n =>
          min ((tcpLocalConfigOf receiveBytes deviceMtu key).pathVersion net.version).initialPathLimit n
        | _ => limit) acc from hs p _ h0 hroom
  intro xs
  induction xs with
  | nil => intro acc hacc _; exact hacc
  | cons e rest ih =>
    intro acc hacc hl
    simp only [List.foldl_cons]
    apply ih _ _ (fun e' he' => hl e' (List.mem_cons_of_mem _ he'))
    cases e with
    | pathMtuReduced t n =>
      have h1 := hl _ List.mem_cons_self t n (.inl rfl)
      simp only [fixedHeaderLen] at h1
      exact Nat.le_min.mpr ⟨hacc, by omega⟩
    | pathMtuConfirmed t n =>
      have h1 := hl _ List.mem_cons_self t n (.inr rfl)
      simp only [fixedHeaderLen] at h1
      exact Nat.le_min.mpr ⟨h0, by omega⟩
    | _ => exact hacc

end main
end TcpLayerTopCloseAbort
