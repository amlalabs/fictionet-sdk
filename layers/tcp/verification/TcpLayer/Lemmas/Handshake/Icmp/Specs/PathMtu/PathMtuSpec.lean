import CodecMeaning
import TcpProtoSpec.Progress
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Congestion.LoweredBeforeDataSpec
import TcpLayer.Lemmas.Handshake.Conn.Specs.UserTimeoutDeadlineSpec
import TcpLayer.Lemmas.Handshake.Icmp.Specs.PathMtu.CongestionLeSmssCap
import TcpLayer.Lemmas.Handshake.Icmp.Specs.Quoted
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Effect.Icmp.Constants
import TcpLayer.Effect.Icmp.PathMtu
import TcpLayer.Effect.Icmp.FlooredPathMss
import TcpLayer.Effect.Congestion.LoweredAfterSyn
import TcpLayer.Effect.Seq.Min64

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopHandshakeSpecs
open TcpLayerTopHandshakeRowSpecs
open TcpLayerTopHandshakeConnSpecs
open TcpLayerTopHandshakeHostSpecs
open TcpLayerTopHandshakeHostLog
open TcpLayerTopHandshakeArriveDispatch
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeIcmpSpecs

/-- Quoted length presented to the IPv4 legacy plateau table by the native writer. -/
def legacyPathMtuInput {B E : Type} (row : conn.Conn B E) (total ihl : U16) : U64 :=
  let options := match row.agreed.stamps with | .Off => 0#u64 | .On => arrive.TIMESTAMPS_LEN
  let send := core.num.U64.saturating_add row.agreed.send_mss options
  let raw := if row.send_cold.path_mss < send then row.send_cold.path_mss else send
  let current := core.num.U64.saturating_add raw 40#u64
  let quoted := core.convert.num.FromU64U16.from total
  if current ≤ quoted then core.num.U64.saturating_sub quoted (core.convert.num.FromU64U16.from ihl)
  else quoted

/-- The IP header of the row's IP version, as a number. -/
private theorem ipLen_val {B E : Type} (row : conn.Conn B E) :
    (TcpEffect.pathIpLen row).val = (match row.ends.network with | .V4 _ _ => 20 | .V6 _ _ => 40) := by
  unfold TcpEffect.pathIpLen TcpEffect.pathV6
  cases row.incarnation.ends.network <;> rfl

/-- The options every segment carries, as a number. -/
private theorem options_val {B E : Type} (row : conn.Conn B E) :
    (TcpEffect.pathOptions row).val = (match row.agreed.stamps with | .Off => 0 | .On => 12) := by
  unfold TcpEffect.pathOptions
  cases row.incarnation.agreed.stamps
  · rfl
  · exact arrive.TIMESTAMPS_LEN_val

private theorem floor_val {B E : Type} (row : conn.Conn B E) :
    (TcpEffect.pathFloor row).val = if quotedNetworkIpv6 row.ends.network then 1280 else 68 := by
  unfold TcpEffect.pathFloor
  rw [pathV6_eq]
  split
  · exact icmp.MTU_MIN_V6_val
  · exact icmp.MTU_MIN_V4_val

private theorem minRead (current candidate : U64) :
    (if candidate < current then candidate else current).val = min current.val candidate.val := by
  by_cases below : candidate < current
  · rw [ite_eq_left below, Nat.min_eq_right (Nat.le_of_lt below)]
  · rw [ite_eq_right below, Nat.min_eq_left (Nat.le_of_not_gt below)]

/-- The legacy plateau input `path_mtu` reads is `legacyPathMtuInput`. -/
private theorem legacy_input {B E : Type} (row : conn.Conn B E) (current : U64) (total ihl : U16)
    (currentMss : seq.min64 row.incarnation.send_cold.path_mss
      (core.num.U64.saturating_add row.incarnation.agreed.send_mss (TcpEffect.pathOptions row)) =
        ok current) :
    TcpEffect.pathQuotedLength current total ihl = legacyPathMtuInput row total ihl := by
  rw [min64_readback _ _ _ currentMss]
  unfold TcpEffect.pathQuotedLength legacyPathMtuInput TcpEffect.pathOptions
  cases row.incarnation.agreed.stamps <;> rfl

/-- Every input has a run of `path_mtu`. -/
private theorem path_mtu_run_exists {B E : Type} (row : conn.Conn B E) (mtu : U32) (total ihl : U16) :
    ∃ after, TcpEffect.PathMtuRun row mtu total ihl after := by
  have ipLe := TcpEffect.pathIpLen_val_le row
  have optLe := TcpEffect.pathOptions_val_le row
  obtain ⟨reportedMtu, reported⟩ : ∃ ro, TcpEffect.PathReported row mtu total ihl ro := by
    cases v6 : TcpEffect.pathV6 row
    · by_cases zero : mtu = 0#u32
      · by_cases noTotal : total = 0#u16
        · exact ⟨none, .unquoted v6 zero noTotal⟩
        · obtain ⟨current, currentMss⟩ := min64_ok row.incarnation.send_cold.path_mss
            (core.num.U64.saturating_add row.incarnation.agreed.send_mss (TcpEffect.pathOptions row))
          obtain ⟨r, plateau⟩ := plateau_below_spec (TcpEffect.pathQuotedLength current total ihl)
          exact ⟨some r, .plateau v6 zero noTotal currentMss plateau⟩
      · exact ⟨some mtu, .given (Or.inr zero)⟩
    · exact ⟨some mtu, .given (Or.inl v6)⟩
  cases reportedMtu with
  | none => exact ⟨row, .unreported reported⟩
  | some r =>
    by_cases below : r < TcpEffect.pathFloor row
    · exact ⟨row, .belowFloor reported below⟩
    · by_cases full : r.val ≤ (TcpEffect.pathIpLen row).val + 20 + (TcpEffect.pathOptions row).val
      · exact ⟨row, .noRoom reported below full⟩
      · have room : (TcpEffect.pathIpLen row).val + 20 + (TcpEffect.pathOptions row).val < r.val := by
          omega
        have roomVal : (core.convert.num.FromU64U32.from r).val = r.val :=
          core.convert.num.FromU64U32.from_val_eq r
        obtain ⟨i2, _, i2Val⟩ := ok_of_spec (UScalar.sub_spec
          (x := core.convert.num.FromU64U32.from r) (y := TcpEffect.pathIpLen row) (by scalar_tac))
        obtain ⟨i3, _, i3Read⟩ := ok_of_spec (UScalar.sub_spec (x := i2) (y := 20#u64)
          (by scalar_tac))
        have rawVal : (TcpEffect.flooredPathMss i3).val =
            max (r.val - (TcpEffect.pathIpLen row).val - 20) 512 := by
          rw [TcpEffect.flooredPathMss_val]; scalar_tac
        generalize TcpEffect.flooredPathMss i3 = rawMss at rawVal
        obtain ⟨mss, _, mssRead⟩ := ok_of_spec (UScalar.sub_spec (x := rawMss)
          (y := TcpEffect.pathOptions row)
          (by have : (TcpEffect.pathOptions row).val ≤ rawMss.val := by omega
              scalar_tac))
        have mssVal : mss.val = rawMss.val - (TcpEffect.pathOptions row).val := by scalar_tac
        obtain ⟨c, window⟩ : ∃ c, TcpEffect.PathWindow row mss c := by
          by_cases lowered : mss < row.incarnation.congestion.mss
          · by_cases before : TcpEffect.pathBeforeData row
            · obtain ⟨cwnd, loweredRun, _, _⟩ :=
                TcpLayerCongestion.lowered_before_data_spec row.incarnation.congestion mss
              exact ⟨_, .beforeData lowered before loweredRun⟩
            · by_cases synAcked : row.incarnation.send.una =
                  core.num.U64.saturating_add row.incarnation.send.iss 1#u64
              · have positive : row.incarnation.congestion.mss.val ≠ 0 := by
                  have : mss.val < row.incarnation.congestion.mss.val := lowered
                  omega
                exact ⟨_, .afterSyn lowered before synAcked
                  (TcpEffect.lowered_after_syn_eq _ mss positive)⟩
              · exact ⟨_, .afterData lowered before synAcked⟩
          · exact ⟨_, .kept lowered⟩
        exact ⟨_, .written reported below room rawVal mssVal window⟩

/-- What a run of `path_mtu` gives, in the terms the readers use. -/
private theorem path_mtu_facts {B E : Type} {row after : conn.Conn B E} {mtu : U32}
    {quoted_total_len quoted_ihl_bytes : U16}
    (run : TcpEffect.PathMtuRun row mtu quoted_total_len quoted_ihl_bytes after) :
    ((after = row ∧ pathMtuReject row.ends.network mtu quoted_total_len) ∨
      ∃ reported : U32, (mtu ≠ 0#u32 → reported = mtu) ∧
        (match row.ends.network with | .V4 _ _ => 20 | .V6 _ _ => 40) + 48 ≤ reported.val ∧
        PathMtuWrite row after reported.val
          (match row.ends.network with | .V4 _ _ => 20 | .V6 _ _ => 40)
          (match row.agreed.stamps with | .Off => 0 | .On => 12) ∧
        (mtu = 0#u32 → quotedNetworkIpv6 row.ends.network = false →
          quoted_total_len ≠ 0#u16 ∧
          icmp.plateau_below (legacyPathMtuInput row quoted_total_len quoted_ihl_bytes) = ok reported)) := by
  have ipVal := ipLen_val row
  have optVal := options_val row
  have floorVal := floor_val row
  have ipLe := TcpEffect.pathIpLen_val_le row
  have optLe := TcpEffect.pathOptions_val_le row
  have v6Read := pathV6_eq row
  -- the floor is above every room the headers leave, so a report at the floor has room
  have floorRoom : ∀ r : U32, ¬ r < TcpEffect.pathFloor row →
      (match row.ends.network with | .V4 _ _ => 20 | .V6 _ _ => 40) + 48 ≤ r.val := by
    intro r atFloor
    have atFloor' : (TcpEffect.pathFloor row).val ≤ r.val := Nat.le_of_not_gt atFloor
    rw [floorVal] at atFloor'
    cases family : row.incarnation.ends.network <;>
      simp only [quotedNetworkIpv6, family, Bool.false_eq_true, ↓reduceIte] at atFloor' ⊢ <;> omega
  cases run with
  | unreported reported =>
    cases reported with
    | unquoted v4 zero noTotal =>
      refine Or.inl ⟨rfl, ?_⟩
      unfold pathMtuReject
      rw [← v6Read, v4]
      simp only [Bool.false_eq_true, ↓reduceIte, zero]
      exact noTotal
  | belowFloor reported below =>
    cases reported with
    | given direct =>
      refine Or.inl ⟨rfl, ?_⟩
      unfold pathMtuReject
      rw [← v6Read]
      cases v6 : TcpEffect.pathV6 row
      · have nonzero : mtu ≠ 0#u32 := by
          rcases direct with h | h
          · rw [v6] at h; cases h
          · exact h
        simp only [Bool.false_eq_true, ↓reduceIte, nonzero]
        simpa only [TcpEffect.pathFloor, v6, Bool.false_eq_true, ↓reduceIte] using below
      · simp only [↓reduceIte]
        simpa only [TcpEffect.pathFloor, v6, ↓reduceIte] using below
    | plateau v4 zero quoted currentMss plateau =>
      exfalso
      have least := plateau_below_at_least_floor plateau
      have below' : _ < (TcpEffect.pathFloor row).val := below
      rw [floorVal, ← v6Read, v4] at below'
      simp only [Bool.false_eq_true, ↓reduceIte] at below'
      omega
  | noRoom reported atFloor full =>
    exfalso
    have least := floorRoom _ atFloor
    rw [ipVal] at full
    omega
  | written reported atFloor room rawVal mssVal window =>
    rename_i r rawMss mss c
    refine Or.inr ⟨r, ?_, floorRoom r atFloor, ?_, ?_⟩
    · cases reported with
      | given direct => exact fun _ => rfl
      | plateau v4 zero => exact fun nonzero => (nonzero zero).elim
    · -- the write
      have cMss : c.mss.val = min row.congestion.mss.val
          (max (r.val - (TcpEffect.pathIpLen row).val - 20) 512 - (TcpEffect.pathOptions row).val) ∧
          c = { row.congestion with mss := c.mss, cwnd := c.cwnd } := by
        cases window with
        | kept notBelow =>
          refine ⟨?_, rfl⟩
          rw [← rawVal, ← mssVal]
          exact (Nat.min_eq_left (Nat.le_of_not_gt notBelow)).symm
        | beforeData below before lowered =>
          obtain ⟨cwnd, loweredRun, _, _⟩ :=
            TcpLayerCongestion.lowered_before_data_spec row.incarnation.congestion mss
          obtain rfl := Result.ok_injective (lowered.symm.trans loweredRun)
          refine ⟨?_, rfl⟩
          change mss.val = _
          rw [← rawVal, ← mssVal]
          exact (Nat.min_eq_right (Nat.le_of_lt below)).symm
        | afterSyn below after synAcked lowered =>
          have positive : row.incarnation.congestion.mss.val ≠ 0 := by
            have : mss.val < row.incarnation.congestion.mss.val := below
            omega
          obtain rfl := Result.ok_injective
            (lowered.symm.trans (TcpEffect.lowered_after_syn_eq _ mss positive))
          refine ⟨?_, rfl⟩
          change mss.val = _
          rw [← rawVal, ← mssVal]
          exact (Nat.min_eq_right (Nat.le_of_lt below)).symm
        | afterData below after dataAcked =>
          refine ⟨?_, rfl⟩
          change mss.val = _
          rw [← rawVal, ← mssVal]
          exact (Nat.min_eq_right (Nat.le_of_lt below)).symm
      have pathRead := minRead row.incarnation.send_cold.path_mss rawMss
      have sendRead := minRead row.incarnation.agreed.send_mss mss
      refine ⟨if rawMss < row.incarnation.send_cold.path_mss then rawMss
          else row.incarnation.send_cold.path_mss,
        if mss < row.incarnation.agreed.send_mss then mss else row.incarnation.agreed.send_mss,
        c.mss, if mss < row.incarnation.agreed.send_mss then true else row.owes,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [pathRead, rawVal, ipVal]
      · rw [sendRead, mssVal, rawVal, ipVal, optVal]
      · rw [cMss.1, ipVal, optVal]
      · rw [sendRead]; exact Nat.min_le_left _ _
      · rw [cMss.1]; exact Nat.min_le_left _ _
      · intro le
        have sendSame : row.agreed.send_mss.val = row.incarnation.agreed.send_mss.val := rfl
        have mssSame : row.congestion.mss.val = row.incarnation.congestion.mss.val := rfl
        rw [sendRead, cMss.1, mssVal, rawVal]
        omega
      · intro same
        apply UScalar.eq_of_val_eq
        rw [sendRead, cMss.1, mssVal, rawVal]
        change min row.agreed.send_mss.val _ = min row.congestion.mss.val _
        rw [same]
      · intro owed
        split
        · rfl
        · rename_i kept
          rcases owed with owed | less
          · exact owed
          · rw [sendRead] at less
            change _ < row.incarnation.agreed.send_mss.val at less
            have : ¬ mss.val < row.incarnation.agreed.send_mss.val := kept
            omega
      · -- the window
        show PathMtuWindow row c.mss c.cwnd
        cases window with
        | kept notBelow =>
          exact ⟨fun _ lowered => absurd lowered (lt_irrefl _),
            fun _ lowered => absurd lowered (lt_irrefl _),
            fun _ lowered => absurd lowered (lt_irrefl _), fun _ => rfl⟩
        | beforeData below before lowered =>
          obtain ⟨cwnd, loweredRun, one, many⟩ :=
            TcpLayerCongestion.lowered_before_data_spec row.incarnation.congestion mss
          obtain rfl := Result.ok_injective (lowered.symm.trans loweredRun)
          exact ⟨fun _ _ small => one small, fun _ _ wide => many wide,
            fun notBefore => (notBefore before).elim, fun notLowered => (notLowered ⟨below, Or.inl before⟩).elim⟩
        | afterSyn below after synAcked lowered =>
          have positive : row.incarnation.congestion.mss.val ≠ 0 := by
            have : mss.val < row.incarnation.congestion.mss.val := below
            omega
          obtain rfl := Result.ok_injective
            (lowered.symm.trans (TcpEffect.lowered_after_syn_eq _ mss positive))
          exact ⟨fun before => (after before).elim, fun before => (after before).elim,
            fun _ _ _ => TcpEffect.afterSynCwnd_val _ mss (Nat.le_of_lt below),
            fun notLowered => (notLowered ⟨below, Or.inr synAcked⟩).elim⟩
        | afterData below after dataAcked =>
          exact ⟨fun before => (after before).elim, fun before => (after before).elim,
            fun _ _ acked => (dataAcked acked).elim, fun _ => rfl⟩
      · -- the row
        unfold TcpEffect.pathWritten
        rw [cMss.2]
    · intro zero v4
      cases reported with
      | given direct =>
        rcases direct with v6 | nonzero
        · rw [v6Read, v4] at v6; cases v6
        · exact (nonzero zero).elim
      | plateau _ _ quoted currentMss plateau =>
        exact ⟨quoted, (legacy_input row _ _ _ currentMss) ▸ plateau⟩

/-- Read the selected limit and all three MSS values from the native MTU write. -/
private theorem path_mtu_exact_with_floor {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (mtu : U32) (quoted_total_len quoted_ihl_bytes : U16) :
    ∃ row', icmp.Conn.path_mtu bR bM eR eM row mtu quoted_total_len quoted_ihl_bytes = ok row' ∧
      ((row' = row ∧ pathMtuReject row.ends.network mtu quoted_total_len) ∨
      ∃ reported : U32, (mtu ≠ 0#u32 → reported = mtu) ∧
        (match row.ends.network with | .V4 _ _ => 20 | .V6 _ _ => 40) + 48 ≤ reported.val ∧
        PathMtuWrite row row' reported.val
          (match row.ends.network with | .V4 _ _ => 20 | .V6 _ _ => 40)
          (match row.agreed.stamps with | .Off => 0 | .On => 12) ∧
        (mtu = 0#u32 → quotedNetworkIpv6 row.ends.network = false →
          quoted_total_len ≠ 0#u16 ∧
          icmp.plateau_below (legacyPathMtuInput row quoted_total_len quoted_ihl_bytes) = ok reported)) := by
  obtain ⟨after, run⟩ := path_mtu_run_exists row mtu quoted_total_len quoted_ihl_bytes
  exact ⟨after, (TcpEffect.path_mtu_effect bR bM eR eM row mtu quoted_total_len quoted_ihl_bytes after).mpr run,
    path_mtu_facts run⟩

/-- Read the selected limit and all three MSS values from the native MTU write. -/
theorem path_mtu_exact_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (mtu : U32) (quoted_total_len quoted_ihl_bytes : U16) :
    ∃ row', icmp.Conn.path_mtu bR bM eR eM row mtu quoted_total_len quoted_ihl_bytes = ok row' ∧
      (row' = row ∨ ∃ reported : U32, (mtu ≠ 0#u32 → reported = mtu) ∧
        PathMtuWrite row row' reported.val
          (match row.ends.network with | .V4 _ _ => 20 | .V6 _ _ => 40)
          (match row.agreed.stamps with | .Off => 0 | .On => 12)) := by
  obtain ⟨after, run, unchanged | ⟨reported, chosen, _, write, _⟩⟩ :=
    path_mtu_exact_with_floor bR bM eR eM row mtu quoted_total_len quoted_ihl_bytes
  · exact ⟨after, run, Or.inl unchanged.1⟩
  · exact ⟨after, run, Or.inr ⟨reported, chosen, write⟩⟩

/-- As `path_mtu_exact_spec`, with the reported MTU at least the IP version's
headers and 48: the floor the native accepts (68 over IPv4, 1280 over IPv6). -/
theorem path_mtu_exact_spec_floor {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (mtu : U32) (quoted_total_len quoted_ihl_bytes : U16) :
    ∃ row', icmp.Conn.path_mtu bR bM eR eM row mtu quoted_total_len quoted_ihl_bytes = ok row' ∧
      (row' = row ∨ ∃ reported : U32, (mtu ≠ 0#u32 → reported = mtu) ∧
        (match row.ends.network with | .V4 _ _ => 20 | .V6 _ _ => 40) + 48 ≤ reported.val ∧
        PathMtuWrite row row' reported.val
          (match row.ends.network with | .V4 _ _ => 20 | .V6 _ _ => 40)
          (match row.agreed.stamps with | .Off => 0 | .On => 12)) := by
  obtain ⟨after, run, unchanged | ⟨reported, chosen, floor, write, _⟩⟩ :=
    path_mtu_exact_with_floor bR bM eR eM row mtu quoted_total_len quoted_ihl_bytes
  · exact ⟨after, run, Or.inl unchanged.1⟩
  · exact ⟨after, run, Or.inr ⟨reported, chosen, floor, write⟩⟩

/-- A native IPv4 zero-MTU write uses the plateau selected after quote correction. -/
theorem path_mtu_legacy_plateau {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    {row after : conn.Conn B E} {total ihl : U16}
    (ipv4 : quotedNetworkIpv6 row.ends.network = false)
    (run : icmp.Conn.path_mtu bR bM eR eM row 0#u32 total ihl = ok after) :
    after = row ∨ ∃ reported : U32, total ≠ 0#u16 ∧
      icmp.plateau_below (legacyPathMtuInput row total ihl) = ok reported ∧
      68 ≤ reported.val ∧ PathMtuWrite row after reported.val 20
        (match row.agreed.stamps with | .Off => 0 | .On => 12) := by
  obtain ⟨observed, native, result⟩ := path_mtu_exact_with_floor bR bM eR eM row 0#u32 total ihl
  have same := TcpLayerScoreboard.ok_inj (native.symm.trans run)
  subst observed
  rcases result with unchanged | ⟨reported, _, floor, write, read⟩
  · exact Or.inl unchanged.1
  · obtain ⟨positive, selected⟩ := read rfl ipv4
    cases family : row.ends.network with
    | V4 _ _ =>
      exact Or.inr ⟨reported, positive, selected, by simpa [family] using floor, by simpa [family] using write⟩
    | V6 _ _ => simp [family, quotedNetworkIpv6] at ipv4

/-- A nonempty IPv4 legacy quote selects a plateau and writes its path bounds. -/
theorem path_mtu_legacy_write_of_nonzero {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    {row after : conn.Conn B E} {total ihl : U16}
    (ipv4 : quotedNetworkIpv6 row.ends.network = false)
    (nonzero : total ≠ 0#u16)
    (run : icmp.Conn.path_mtu bR bM eR eM row 0#u32 total ihl = ok after) :
    ∃ reported : U32, icmp.plateau_below (legacyPathMtuInput row total ihl) = ok reported ∧
      68 ≤ reported.val ∧ PathMtuWrite row after reported.val 20
        (match row.agreed.stamps with | .Off => 0 | .On => 12) := by
  obtain ⟨observed, native, result⟩ := path_mtu_exact_with_floor bR bM eR eM row 0#u32 total ihl
  have same := TcpLayerScoreboard.ok_inj (native.symm.trans run)
  subst observed
  rcases result with ⟨_, rejected⟩ | ⟨reported, _, floor, write, read⟩
  · exact False.elim (nonzero (by simpa [pathMtuReject, ipv4] using rejected))
  · obtain ⟨_, selected⟩ := read rfl ipv4
    cases family : row.ends.network with
    | V4 _ _ => exact ⟨reported, selected, by simpa [family] using floor, by simpa [family] using write⟩
    | V6 _ _ => simp [family, quotedNetworkIpv6] at ipv4

/-- An explicit MTU at or above the family floor writes its path bounds. -/
theorem path_mtu_explicit_write_of_ge_floor {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    {row after : conn.Conn B E} {mtu : U32} {total ihl : U16}
    (floor : (if quotedNetworkIpv6 row.ends.network then 1280 else 68) ≤ mtu.val)
    (run : icmp.Conn.path_mtu bR bM eR eM row mtu total ihl = ok after) :
    PathMtuWrite row after mtu.val (match row.ends.network with | .V4 _ _ => 20 | .V6 _ _ => 40)
      (match row.agreed.stamps with | .Off => 0 | .On => 12) := by
  have nonzero : mtu ≠ 0#u32 := by
    intro zero
    rw [zero] at floor
    split at floor <;> scalar_tac
  obtain ⟨observed, native, result⟩ := path_mtu_exact_with_floor bR bM eR eM row mtu total ihl
  have same := TcpLayerScoreboard.ok_inj (native.symm.trans run)
  subst observed
  rcases result with ⟨_, rejected⟩ | ⟨reported, chosen, _, write, _⟩
  · unfold pathMtuReject at rejected
    split at rejected <;> rename_i version
    · simp only [version, ↓reduceIte] at floor
      change mtu.val < icmp.MTU_MIN_V6.val at rejected
      rw [show icmp.MTU_MIN_V6.val = 1280 by rewrite [icmp.MTU_MIN_V6_eq]; decide] at rejected
      omega
    · simp only [version, Bool.false_eq_true, ↓reduceIte, nonzero] at floor rejected
      change mtu.val < icmp.MTU_MIN_V4.val at rejected
      rw [show icmp.MTU_MIN_V4.val = 68 by rewrite [icmp.MTU_MIN_V4_eq]; decide] at rejected
      omega
  · obtain rfl := chosen nonzero
    exact write

#print axioms path_mtu_legacy_write_of_nonzero

#print axioms path_mtu_explicit_write_of_ge_floor

/-- The native path MTU writer preserves room for the largest supported
Timestamp option when the row already has that room. -/
theorem path_mtu_preserves_floor {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    {row row' : conn.Conn B E} (mtu : U32) (quoted_total_len quoted_ihl_bytes : U16)
    (h : icmp.Conn.path_mtu bR bM eR eM row mtu quoted_total_len quoted_ihl_bytes = ok row')
    (floor : 27 < row.send_cold.path_mss.val) : 27 < row'.send_cold.path_mss.val := by
  obtain ⟨after, run, outcome⟩ :=
    path_mtu_exact_with_floor bR bM eR eM row mtu quoted_total_len quoted_ihl_bytes
  rw [h] at run
  obtain rfl := TcpLayerArrive.ok_inj run
  rcases outcome with unchanged | ⟨reported, _, room, write, _⟩
  · rwa [unchanged.1]
  · obtain ⟨pmss, _, _, _, path, _, _, _, _, _, _, _, _, shape⟩ := write
    rw [shape]
    change 27 < pmss.val
    rw [path]
    omega

#print axioms path_mtu_preserves_floor

theorem path_mtu_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (mtu : U32) (quoted_total_len quoted_ihl_bytes : U16) :
    ∃ row', icmp.Conn.path_mtu bR bM eR eM row mtu quoted_total_len quoted_ihl_bytes = ok row' ∧
      (row' = row ∨
       ∃ pmss smss cmss cwnd : U64, ∃ ow : Bool,
         smss.val ≤ row.agreed.send_mss.val ∧
         cmss.val ≤ row.congestion.mss.val ∧
         (row.agreed.send_mss.val ≤ row.congestion.mss.val → smss.val ≤ cmss.val) ∧
         (row.agreed.send_mss = row.congestion.mss → smss = cmss) ∧
         (row.owes = true ∨ smss.val < row.agreed.send_mss.val → ow = true) ∧
         row' = { row with
           owes := ow,
           incarnation.agreed := { row.agreed with send_mss := smss },
           incarnation.congestion := { row.congestion with mss := cmss, cwnd := cwnd },
           incarnation.send_cold := { row.send_cold with path_mss := pmss } }) := by
  obtain ⟨after, run, unchanged | ⟨_, _, update⟩⟩ :=
    path_mtu_exact_spec bR bM eR eM row mtu quoted_total_len quoted_ihl_bytes
  · exact ⟨after, run, Or.inl unchanged⟩
  · obtain ⟨pmss, smss, cmss, owes, _, _, _, send, cong, bound, equal, owed, _, rowEq⟩ := update
    exact ⟨after, run, Or.inr ⟨pmss, smss, cmss, after.congestion.cwnd, owes, send, cong, bound, equal, owed, rowEq⟩⟩

end TcpLayerTopHandshakeIcmpSpecs
