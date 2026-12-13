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
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Handshake.Icmp.Specs.PathMtu.CongestionLeSmssCap
import TcpLayer.Lemmas.Handshake.Icmp.Specs.PathMtu.PathMtuSpec
import TcpLayer.Lemmas.Handshake.Icmp.Specs.Quoted
import TcpLayer.Lemmas.Handshake.UserTrace.RtoAtReactionSnocUser
import TcpLayer.Lemmas.Recoverable.Entry
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Path.Native.CapAfterWrite
import TcpLayer.Lemmas.Row.Reads.FinAckOwedOfMono
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Effect.Icmp.Constants
import TcpLayer.Effect.Icmp.PlateauBelow

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopArriveOver
open TcpLayerTopRowPath TcpLayerTopRowPathNative
open TcpLayerTopHandshakeSpecs
open TcpLayerTopHandshakeRowSpecs
open TcpLayerTopHandshakeConnSpecs
open TcpLayerTopHandshakeHostSpecs
open TcpLayerTopHandshakeHostLog
open TcpLayerTopHandshakeArriveDispatch
open TcpLayerTopHandshakeUserTrace
open TcpLayerTopHandshakeReclaim
open TcpLayerTopHandshakeIcmpTrace
open TcpLayerTopHandshakeIcmpSpecs
open TcpLayerTopRecoverable

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeArriveIcmpNoReduce

open TcpLayerScoreboard (ok_inj)

/-! # Phase 1 (`Handshake`): Selected PMTU no-reduction return for matched ICMP `TooBig` arrivals

Proves the selected path-MTU no-reduction return (`TcpLayerTopHandshakeArriveIcmpNoReduce`)
for matched in-flight ICMP `TooBig` arrivals (`ArriveObl`, `ArriveOblRecords`, and
`ArriveOblPlus` over `TcpTopInvPlus`), carrying the selected record and its
live path limit (`RowPathCong` / `RowRecords` / `RowsInvPlus`):

1. **Explicit PMTU report at or above the current path limit** (or below the
   IPv4 68-octet / IPv6 1280-octet family floor), where the reported transport
   limit does not lower the live RFC path limit (`noCut`), so no
   `.pathMtuReduced` wire event is required in the endpoint log and
   `congestion.mss` is unchanged on established rows.
2. **Legacy IPv4 zero-MTU quiet floor / plateau decision** (`v6 = false ∧ mtu = 0#u32`),
   covering both the quiet floor (`quoted_total_len = 0`,
   or `currentLimit ≤ 48`) and the non-reducing plateau (`48 < currentLimit` with
   `currentLimit ≤ reported - 20`, which forces `alreadyBelowQuote = true`, i.e.
   `currentLimit + 20 < quotedLength`), where no `.pathMtuReduced` event is logged
   and `RowPathCong` / `RowRecords` are preserved.
-/

/-! ## Pure `icmp.plateau_below` and `icmp.Conn.path_mtu` no-reduction facts -/

/-- Every return value of `icmp.plateau_below` is at least the IPv4 68-octet floor,
strictly below the input when above 68, and forces an input above 2002 when at least 1500. -/
theorem plateau_below_facts {x : U64} {rep : U32}
    (h : icmp.plateau_below x = ok rep) :
    68 ≤ rep.val ∧ (68 < rep.val → rep.val < x.val) ∧ (1500 ≤ rep.val → 2002 < x.val) := by
  rw [TcpEffect.plateau_below_eq, TcpEffect.plateauBelow, icmp.MTU_MIN_V4_eq] at h
  split_ifs at h <;> simp only [ok.injEq] at h <;> subst h <;> scalar_tac

/-- A nonzero IPv4 quote supplies the actual plateau selected by the native writer. -/
theorem path_mtu_legacy_write_of_nonzero {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    {row after : conn.Conn B E} {total ihl : U16}
    (ipv4 : quotedNetworkIpv6 row.ends.network = false)
    (nonzero : total ≠ 0#u16)
    (run : icmp.Conn.path_mtu bR bM eR eM row 0#u32 total ihl = ok after) :
    ∃ reported : U32,
      icmp.plateau_below (legacyPathMtuInput row total ihl) = ok reported ∧
      68 ≤ reported.val ∧
      PathMtuWrite row after reported.val 20 (rowOptions row) := by
  cases stamps : row.agreed.stamps <;>
    simpa only [rowOptions, stamps] using
      (TcpLayerTopHandshakeIcmpSpecs.path_mtu_legacy_write_of_nonzero bR bM eR eM ipv4 nonzero run)

theorem path_mtu_explicit_write_of_ge_floor {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    {row after : conn.Conn B E} {mtu : U32} {total ihl : U16}
    (floor : (if quotedNetworkIpv6 row.ends.network then 1280 else 68) ≤ mtu.val)
    (run : icmp.Conn.path_mtu bR bM eR eM row mtu total ihl = ok after) :
    PathMtuWrite row after mtu.val (rowIpHeader row) (rowOptions row) := by
  cases family : row.ends.network <;> cases stamps : row.agreed.stamps <;>
    simpa only [rowIpHeader, rowOptions, family, stamps] using
      (TcpLayerTopHandshakeIcmpSpecs.path_mtu_explicit_write_of_ge_floor bR bM eR eM floor run)

theorem u64_sat_sub_val (x y : U64) :
    (core.num.U64.saturating_sub x y).val = x.val - y.val := by
  unfold core.num.U64.saturating_sub UScalar.saturating_sub
  have hlt : x.val - y.val < 2 ^ UScalarTy.U64.numBits := by
    have := x.hBounds; omega
  change (BitVec.ofNat _ (x.val - y.val)).toNat = _
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

/-- A lowered SMSS is positive: the report's room is above the IP and TCP headers and the
options (icmp.rs: `room > ip + 20 + options`), so `room - ip - 20 - options >= 1`. -/
theorem pmtu_cmss_pos {Bf Rn : Type}
    (bR : core.convert.AsRef Bf (Slice U8)) (bM : core.convert.AsMut Bf (Slice U8))
    (eR : core.convert.AsRef Rn (Slice assemble.Run)) (eM : core.convert.AsMut Rn (Slice assemble.Run))
    {row reduced : conn.Conn Bf Rn} {inc : Inc Msg}
    (path : RowPathCong deviceMtu row inc) (four : HasFourTuple row.state) (liveRow : row.state ≠ .TimeWait)
    (mtu : U32) (total ihl : U16)
    (run : icmp.Conn.path_mtu bR bM eR eM row mtu total ihl = ok reduced) :
    reduced.congestion.mss.val < row.congestion.mss.val → 0 < reduced.congestion.mss.val := by
  rcases path_mtu_row_path bR bM eR eM mtu total ihl run path four liveRow with
      same | ⟨reported, _, big, write, _⟩
  · subst reduced
    exact fun h => absurd h (Nat.lt_irrefl _)
  · obtain ⟨_, _, cmss, _, _, _, hcm_min, _, _, _, _, _, _, hshape⟩ := write
    have hcm : reduced.congestion.mss = cmss := by rw [hshape]
    rw [hcm]
    intro hlt
    omega

/-! ## Single-entry `.icmp` trace observers, `EndpointTraceUntimed`, and `RowRecords` -/

theorem lastReductionOffset_snoc_icmp {M : Type} (a : Agreed) (tr : List (Entry M)) (t : Nat)
    (err : IcmpError M) :
    lastReductionOffset a (tr ++ [.icmp t err]) = lastReductionOffset a tr := by
  unfold lastReductionOffset
  rw [prefixes_snoc, List.foldl_append]
  rfl

/-- `RowReads.iss_guard` across the PMTU update. The state, SND.UNA, ISS, the data end, the
hold and the marker are kept. At SND.UNA = ISS a lowered SMSS follows `PathMtuWindow`: a window of
at most one SMSS stays at most the old one (the old guard), and a larger one becomes
`min cwnd (initialWindow cmss)`, above `cmss` since a cut SMSS is positive (icmp.rs:
`room > ip + 20 + options`); an unlowered SMSS keeps the window. -/
theorem issGuard_of_pmtu_no_reduce {Bf Rn : Type} {row row' : conn.Conn Bf Rn}
    {pmss smss cmss cwnd : U64} {ow : Bool}
    (old : TcpLayerTopRowReads.IssGuard row)
    (hshape : row' = { row with
      owes := ow,
      incarnation.agreed := { row.agreed with send_mss := smss },
      incarnation.congestion := { row.congestion with mss := cmss, cwnd := cwnd },
      incarnation.send_cold := { row.send_cold with path_mss := pmss } })
    (hwin : PathMtuWindow row cmss cwnd) (hcmle : cmss.val ≤ row.congestion.mss.val)
    (hcpos : cmss.val < row.congestion.mss.val → 0 < cmss.val) :
    TcpLayerTopRowReads.IssGuard row' := by
  subst hshape
  intro st hu
  obtain ⟨hold, guard, wait⟩ := old st hu
  exact ⟨hold, fun hle => guard (hwin.small_of_small hcmle (Or.inr hu) hcpos hle),
    fun hm hle => wait hm (hwin.small_of_small hcmle (Or.inr hu) hcpos hle)⟩

#print axioms plateau_below_facts
#print axioms path_mtu_legacy_write_of_nonzero
#print axioms path_mtu_explicit_write_of_ge_floor
end TcpLayerTopHandshakeArriveIcmpNoReduce
