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
import TcpLayer.Lemmas.Handshake.Icmp.Specs.Quoted
import TcpLayer.Lemmas.Handshake.Reclaim.AgreedOkSnocClosed
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Icmp.Constants
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Icmp.PathMtu
import TcpLayer.Effect.Seq.Min64
import TcpLayer.Effect.Icmp.PlateauBelow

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

/-! # TcpLayerTopHandshakeIcmpSpecs: path_mtu_spec: the Path MTU window, the floor and the legacy plateau -/

/-! ## `path_mtu_spec`, `icmp_reading_spec`, `icmp_error_spec`, `seqInFlight_of_lift_seq`, `abort_syn_sent_spec` -/

theorem plateau_below_spec (mtu : U64) :
    ∃ r : U32, icmp.plateau_below mtu = ok r := by
  exact ⟨_, TcpEffect.plateau_below_eq mtu⟩

theorem min64_readback (a b result : U64) (run : seq.min64 a b = ok result) :
    result = if a < b then a else b := by
  simp only [TcpEffect.min64_eq, TcpEffect.lesser] at run
  split at run <;> rename_i branch
  · rw [ite_eq_left branch]
    exact (TcpLayerScoreboard.ok_inj run).symm
  · rw [ite_eq_right branch]
    exact (TcpLayerScoreboard.ok_inj run).symm

/-- Whether no data has gone out before our SYN is acknowledged: SYN-RECEIVED,
or SND.UNA = ISS. -/
abbrev PathPreData {B E : Type} (row : conn.Conn B E) : Prop :=
  row.state = .SynReceived ∨ row.send.una = row.send.iss

/-- Whether our SYN is acknowledged and no data yet: SND.UNA = ISS + 1. -/
abbrev PathSynAcked {B E : Type} (row : conn.Conn B E) : Prop :=
  row.send.una = core.num.U64.saturating_add row.send.iss 1#u64

/-- The congestion window `cwnd` after a path MTU write lowered the SMSS to
`mss` (`icmp.rs` `path_mtu`). Before any data is sent (SYN-RECEIVED, or
SND.UNA = ISS) the window is capped at the initial window of the new SMSS, and
at one new SMSS when it was one SMSS (RFC 5681 section 3.1,
`lowered_before_data`); after our SYN is acknowledged and before any data is
(SND.UNA = ISS + 1) it keeps its number of segments, `cwnd * mss / SMSS`
(`lowered_after_syn`); otherwise, and when the SMSS is not lowered, it is
kept. -/
structure PathMtuWindow {B E : Type} (row : conn.Conn B E) (mss cwnd : U64) : Prop where
  one_segment : PathPreData row → mss < row.congestion.mss →
    row.congestion.cwnd.val ≤ row.congestion.mss.val →
    cwnd.val = min row.congestion.cwnd.val mss.val
  initial : PathPreData row → mss < row.congestion.mss →
    row.congestion.mss.val < row.congestion.cwnd.val →
    cwnd.val = min row.congestion.cwnd.val (initialWindow mss.val)
  segments : ¬ PathPreData row → mss < row.congestion.mss → PathSynAcked row →
    cwnd.val = row.congestion.cwnd.val * mss.val / row.congestion.mss.val
  kept : ¬ (mss < row.congestion.mss ∧ (PathPreData row ∨ PathSynAcked row)) →
    cwnd = row.congestion.cwnd

/-- Reducing the path MSS can only reduce the current window. -/
theorem PathMtuWindow.cwnd_le {B E : Type} {row : conn.Conn B E} {mss cwnd : U64}
    (w : PathMtuWindow row mss cwnd) : cwnd.val ≤ row.congestion.cwnd.val := by
  by_cases lowered : mss < row.congestion.mss
  · by_cases pre : PathPreData row
    · by_cases one : row.congestion.cwnd.val ≤ row.congestion.mss.val
      · rw [w.one_segment pre lowered one]; exact Nat.min_le_left _ _
      · rw [w.initial pre lowered (Nat.lt_of_not_le one)]; exact Nat.min_le_left _ _
    · by_cases acked : PathSynAcked row
      · rw [w.segments pre lowered acked]
        apply Nat.div_le_of_le_mul
        rw [Nat.mul_comm row.congestion.mss.val]
        exact Nat.mul_le_mul_left _ (Nat.le_of_lt lowered)
      · exact Nat.le_of_eq (congrArg UScalar.val (w.kept fun h => h.2.elim pre acked))
  · exact Nat.le_of_eq (congrArg UScalar.val (w.kept fun h => lowered h.1))

/-- RFC 5681 section 3.1 across the pre-data path reduction of a SYN-RECEIVED
row, or of a row at SND.UNA = ISS: the window stays within the initial window of the new SMSS, and at one
SMSS when it was (`lowered_before_data`). -/
theorem PathMtuWindow.synRecv_cap {B E : Type} {row : conn.Conn B E} {mss cwnd : U64}
    (w : PathMtuWindow row mss cwnd) (hle : mss.val ≤ row.congestion.mss.val)
    (hsr : row.state = .SynReceived ∨ row.send.una = row.send.iss)
    (hiw : row.congestion.cwnd.val ≤ initialWindow row.congestion.mss.val) :
    cwnd.val ≤ initialWindow mss.val ∧
      (row.congestion.cwnd.val ≤ row.congestion.mss.val → cwnd.val ≤ mss.val) := by
  have le_iw : ∀ m : Nat, m ≤ initialWindow m := by
    intro m
    unfold initialWindow initialWindowSegments
    split
    · omega
    · split <;> omega
  by_cases hlt : mss.val < row.congestion.mss.val
  · by_cases hc : row.congestion.cwnd.val ≤ row.congestion.mss.val
    · have e := w.one_segment hsr hlt hc
      have hm : min row.congestion.cwnd.val mss.val ≤ mss.val := Nat.min_le_right _ _
      refine ⟨?_, fun _ => ?_⟩
      · rw [e]; exact Nat.le_trans hm (le_iw _)
      · rw [e]; exact hm
    · have e := w.initial hsr hlt (Nat.lt_of_not_le hc)
      refine ⟨?_, fun h => absurd h hc⟩
      rw [e]; exact Nat.min_le_right _ _
  · have e := w.kept (fun h => hlt h.1)
    have heq : mss.val = row.congestion.mss.val := by omega
    rw [e, heq]
    exact ⟨hiw, id⟩

/-- A cut SMSS is positive: the written path MSS `min path (room - ip - 20)` stays above 12
(`path_mtu_preserves_floor`) and the options are at most 12, so a cut SMSS
`room - ip - 20 - options` below the old one is at least 1. -/
theorem cut_mss_pos {pm cm path mss room ip options : Nat}
    (hp : pm = min path (room - ip - 20)) (hc : cm = min mss (room - ip - 20 - options))
    (ho : options ≤ 12) (floor : 12 < pm) : cm < mss → 0 < cm := by
  omega

/-- A window of at most the new SMSS after the path MSS update came from a window of at most the
old SMSS, for a SYN-RECEIVED row or a row at SND.UNA = ISS whose lowered SMSS is positive: a larger
window becomes `min cwnd (initialWindow mss)`, and `mss < initialWindow mss` for `0 < mss`. -/
theorem PathMtuWindow.small_of_small {B E : Type} {row : conn.Conn B E} {mss cwnd : U64}
    (w : PathMtuWindow row mss cwnd) (hle : mss.val ≤ row.congestion.mss.val)
    (hsr : row.state = .SynReceived ∨ row.send.una = row.send.iss)
    (hpos : mss.val < row.congestion.mss.val → 0 < mss.val)
    (hsmall : cwnd.val ≤ mss.val) :
    row.congestion.cwnd.val ≤ row.congestion.mss.val := by
  have lt_iw : ∀ m : Nat, 0 < m → m < initialWindow m := by
    intro m hm
    unfold initialWindow initialWindowSegments
    split
    · omega
    · split <;> omega
  by_cases hlt : mss.val < row.congestion.mss.val
  · refine Classical.byContradiction fun hc => ?_
    have e := w.initial hsr hlt (Nat.lt_of_not_le hc)
    have hp := lt_iw _ (hpos hlt)
    rw [e] at hsmall
    omega
  · have e := w.kept (fun h => hlt h.1)
    have heq : mss.val = row.congestion.mss.val := by omega
    rw [e] at hsmall
    omega

/-- A window above one SMSS stays above the new SMSS across the path MSS update,
for a row with data not yet sent or whose SYN is not just acknowledged: a
lowered SMSS with the window following it gives `min cwnd (initialWindow mss)`,
above `mss` for `0 < mss`; otherwise the window is kept and the SMSS does not
grow. (At SND.UNA = ISS + 1 the window keeps its number of segments,
`cwnd * mss / SMSS`, which rounds down to `mss` for a window just above one
SMSS.) -/
theorem PathMtuWindow.wide_of_wide {B E : Type} {row : conn.Conn B E} {mss cwnd : U64}
    (w : PathMtuWindow row mss cwnd) (hle : mss.val ≤ row.congestion.mss.val)
    (hpos : mss.val < row.congestion.mss.val → 0 < mss.val)
    (notSynAcked : PathPreData row ∨ ¬ PathSynAcked row)
    (wide : row.congestion.mss.val < row.congestion.cwnd.val) : mss.val < cwnd.val := by
  have lt_iw : ∀ m : Nat, 0 < m → m < initialWindow m := by
    intro m hm
    unfold initialWindow initialWindowSegments
    split
    · omega
    · split <;> omega
  by_cases lowered : mss < row.congestion.mss
  · rcases notSynAcked with pre | notAcked
    · have e := w.initial pre lowered wide
      have hlt : mss.val < row.congestion.mss.val := lowered
      have hp := lt_iw _ (hpos hlt)
      rw [e]
      omega
    · by_cases pre : PathPreData row
      · have e := w.initial pre lowered wide
        have hlt : mss.val < row.congestion.mss.val := lowered
        have hp := lt_iw _ (hpos hlt)
        rw [e]
        omega
      · rw [w.kept fun h => h.2.elim pre notAcked]
        have hlt : mss.val < row.congestion.mss.val := lowered
        omega
  · rw [w.kept fun h => lowered h.1]
    omega

/-- A row whose SND.UNA is at most ISS has sent no data or is not just past
its SYN. -/
theorem opening_of_una_le_iss {B E : Type} {row : conn.Conn B E}
    (le : row.send.una.val ≤ row.send.iss.val) : PathPreData row ∨ ¬ PathSynAcked row := by
  by_cases same : row.send.una = row.send.iss
  · exact Or.inl (Or.inr same)
  · right
    intro acked
    have value := congrArg UScalar.val acked
    rw [TcpLayerTopHandshakeConnSpecs.sat_add_u64_val_far, seq.FAR_val] at value
    have one : (1#u64 : U64).val = 1 := rfl
    have differ : row.send.una.val ≠ row.send.iss.val := fun h => same (UScalar.eq_of_val_eq h)
    have bound : row.send.iss.val < 18446744073709551616 := row.send.iss.hBounds
    rw [one] at value
    omega

/-- A window of at least one SMSS stays at least one (new) SMSS. -/
theorem PathMtuWindow.mss_le_cwnd {B E : Type} {row : conn.Conn B E} {mss cwnd : U64}
    (w : PathMtuWindow row mss cwnd) (hle : mss.val ≤ row.congestion.mss.val)
    (floor : row.congestion.mss.val ≤ row.congestion.cwnd.val) : mss.val ≤ cwnd.val := by
  have le_iw : ∀ m : Nat, m ≤ initialWindow m := by
    intro m
    unfold initialWindow initialWindowSegments
    split
    · omega
    · split <;> omega
  by_cases lowered : mss < row.congestion.mss
  · by_cases pre : PathPreData row
    · by_cases one : row.congestion.cwnd.val ≤ row.congestion.mss.val
      · rw [w.one_segment pre lowered one]; omega
      · rw [w.initial pre lowered (Nat.lt_of_not_le one)]
        have := le_iw mss.val
        omega
    · by_cases acked : PathSynAcked row
      · rw [w.segments pre lowered acked]
        have positive : 0 < row.congestion.mss.val := Nat.lt_of_le_of_lt (Nat.zero_le _) lowered
        apply (Nat.le_div_iff_mul_le positive).mpr
        rw [Nat.mul_comm row.congestion.cwnd.val]
        exact Nat.mul_le_mul_left _ floor
      · rw [w.kept fun h => h.2.elim pre acked]; omega
  · rw [w.kept fun h => lowered h.1]; omega

/-- A window of at most one SMSS stays at most one (new) SMSS while no data is
sent or our SYN is just acknowledged: the one segment after a lost SYN
(RFC 5681 section 3.1). -/
theorem PathMtuWindow.small_of_opening {B E : Type} {row : conn.Conn B E} {mss cwnd : U64}
    (w : PathMtuWindow row mss cwnd) (hle : mss.val ≤ row.congestion.mss.val)
    (opening : PathPreData row ∨ PathSynAcked row)
    (small : row.congestion.cwnd.val ≤ row.congestion.mss.val) : cwnd.val ≤ mss.val := by
  by_cases lowered : mss < row.congestion.mss
  · by_cases pre : PathPreData row
    · rw [w.one_segment pre lowered small]; exact Nat.min_le_right _ _
    · have acked : PathSynAcked row := opening.resolve_left pre
      rw [w.segments pre lowered acked]
      apply Nat.div_le_of_le_mul
      exact Nat.mul_le_mul_right _ small
  · rw [w.kept fun h => lowered h.1]
    have : mss.val = row.congestion.mss.val := Nat.le_antisymm hle (Nat.le_of_not_gt lowered)
    omega

/-- Once data has gone out the window is at least the old one rescaled to the
new SMSS: it is kept, or (at SND.UNA = ISS + 1) exactly that. -/
theorem PathMtuWindow.scaled_le_of_sent {B E : Type} {row : conn.Conn B E} {mss cwnd : U64}
    (w : PathMtuWindow row mss cwnd) (hle : mss.val ≤ row.congestion.mss.val)
    (sent : ¬ PathPreData row) :
    row.congestion.cwnd.val * mss.val / row.congestion.mss.val ≤ cwnd.val := by
  have scaledLe : row.congestion.cwnd.val * mss.val / row.congestion.mss.val ≤
      row.congestion.cwnd.val := by
    rcases Nat.eq_zero_or_pos row.congestion.mss.val with zero | pos
    · rw [zero, Nat.div_zero]; exact Nat.zero_le _
    · apply Nat.div_le_of_le_mul
      rw [Nat.mul_comm row.congestion.mss.val]
      exact Nat.mul_le_mul_left _ hle
  by_cases lowered : mss < row.congestion.mss
  · by_cases acked : PathSynAcked row
    · rw [w.segments sent lowered acked]
    · rw [w.kept fun h => h.2.elim sent acked]; exact scaledLe
  · rw [w.kept fun h => lowered h.1]; exact scaledLe

def PathMtuWrite {B E : Type} (row after : conn.Conn B E) (room ip options : Nat) : Prop :=
  ∃ pmss smss cmss : U64, ∃ owes : Bool,
    pmss.val = min row.send_cold.path_mss.val (room - ip - 20) ∧
    smss.val = min row.agreed.send_mss.val (room - ip - 20 - options) ∧
    cmss.val = min row.congestion.mss.val (room - ip - 20 - options) ∧
    smss.val ≤ row.agreed.send_mss.val ∧
    cmss.val ≤ row.congestion.mss.val ∧
    (row.agreed.send_mss.val ≤ row.congestion.mss.val → smss.val ≤ cmss.val) ∧
    (row.agreed.send_mss = row.congestion.mss → smss = cmss) ∧
    (row.owes = true → owes = true) ∧
    PathMtuWindow row cmss after.congestion.cwnd ∧
    after = { row with
      owes := owes,
      incarnation.agreed := { row.agreed with send_mss := smss },
      incarnation.congestion := { row.congestion with mss := cmss, cwnd := after.congestion.cwnd },
      incarnation.send_cold := { row.send_cold with path_mss := pmss } }

def pathMtuReject
    (network : fictionet_proto_tcp.segment.Network) (mtu : U32) (total : U16) : Prop :=
  if quotedNetworkIpv6 network then mtu < icmp.MTU_MIN_V6
  else if mtu = 0#u32 then total = 0#u16 else mtu < icmp.MTU_MIN_V4

theorem plateau_below_at_least_floor {x : U64} {reported : U32}
    (run : icmp.plateau_below x = ok reported) : 68 ≤ reported.val := by
  rw [TcpEffect.plateau_below_eq, TcpEffect.plateauBelow, icmp.MTU_MIN_V4_eq] at run
  split_ifs at run <;> simp only [ok.injEq] at run <;> subst run <;> scalar_tac

theorem pathV6_eq {B E : Type} (row : conn.Conn B E) :
    TcpEffect.pathV6 row = quotedNetworkIpv6 row.ends.network := by
  unfold TcpEffect.pathV6 quotedNetworkIpv6
  cases row.incarnation.ends.network <;> rfl

theorem min64_ok (a b : U64) : ∃ m, seq.min64 a b = ok m := by
  simp only [TcpEffect.min64_eq, TcpEffect.lesser]
  split <;> exact ⟨_, rfl⟩

/-- A report below the family floor preserves the whole native row. -/
theorem path_mtu_below_floor {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (mtu : U32) (total ihl : U16)
    (below : if quotedNetworkIpv6 row.ends.network then mtu < icmp.MTU_MIN_V6
      else mtu ≠ 0#u32 ∧ mtu < icmp.MTU_MIN_V4) :
    icmp.Conn.path_mtu bR bM eR eM row mtu total ihl = ok row := by
  apply (TcpEffect.path_mtu_effect bR bM eR eM row mtu total ihl row).mpr
  cases family : quotedNetworkIpv6 row.ends.network
  · have rejected : mtu ≠ 0#u32 ∧ mtu < icmp.MTU_MIN_V4 := by
      simpa only [family, Bool.false_eq_true, ↓reduceIte] using below
    have v4 : TcpEffect.pathV6 row = false := (pathV6_eq row).trans family
    refine .belowFloor (.given (Or.inr rejected.1)) ?_
    simp only [TcpEffect.pathFloor, v4, Bool.false_eq_true, ↓reduceIte]
    exact rejected.2
  · have small : mtu < icmp.MTU_MIN_V6 := by simpa only [family, ↓reduceIte] using below
    have v6 : TcpEffect.pathV6 row = true := (pathV6_eq row).trans family
    refine .belowFloor (.given (Or.inl v6)) ?_
    simp only [TcpEffect.pathFloor, v6, ↓reduceIte]
    exact small

/-- A path-limit reduction caps SMSS while preserving the prior handshake and route observations. -/
theorem smssCap_append_icmp_path_reduction {M : Type} (cfg : LocalConfig) (net : Network)
    (a : Agreed) (tr : List (Entry M)) (t limit : Nat) (ie : IcmpError M) :
    smssCap cfg net a (tr ++ [.icmp t ie, .wire (.pathMtuReduced t limit)]) =
      min (smssCap cfg net a tr)
        (limit - (fixedHeaderLen + (if tsOkNow a (proj tr) then 12 else 0)) - routeOptionFloor net tr) := by
  let reduction : Event := .pathMtuReduced t limit
  have projected :
      proj (tr ++ [.icmp t ie, .wire reduction]) = proj tr ++ [reduction] := by
    unfold proj
    rw [List.filterMap_append]
    rfl
  have rx : rxs (proj tr ++ [reduction]) = rxs (proj tr) := by
    simp [rxs, reduction, List.filterMap_append, Event.rx?]
  have tx : txs (proj tr ++ [reduction]) = txs (proj tr) := by
    simp [txs, reduction, List.filterMap_append, Event.tx?]
  have peers : peerSyns (proj tr ++ [reduction]) = peerSyns (proj tr) := by
    simp [peerSyns, rx, TcpLayerTopHandshakeReclaim.withPrefix_snoc, reduction,
      List.findSome?_append]
  have stamps : tsOkNow a (proj tr ++ [reduction]) = tsOkNow a (proj tr) := by
    simp [tsOkNow, handshakeSeen, peerSyn, ourSyns, rx, tx, peers]
  have sendMss : sendMssNow net.version a (proj tr ++ [reduction]) =
      sendMssNow net.version a (proj tr) := by
    simp [sendMssNow, peerSyn, rx]
  have route : routeOptionFloor net (tr ++ [.icmp t ie, .wire reduction]) = routeOptionFloor net tr := by
    simp [routeOptionFloor, userRoute, returnRoutes, lastCall_append, lastCall, List.filterMap_append]
  change smssCap cfg net a (tr ++ [.icmp t ie, .wire reduction]) = _
  unfold smssCap
  rw [projected, sendMss, stamps, route]
  simp only [pathLimit, List.foldl_append, List.foldl_cons, List.foldl_nil, reduction, effSndMss]
  omega

/-- Read the congestion record bound after a native MTU reduction on a route without options. -/
theorem PathMtuWrite.congestion_le_smssCap {B E M : Type} {row after : conn.Conn B E}
    {room ip options : Nat} (write : PathMtuWrite row after room ip options)
    (cfg : LocalConfig) (net : Network) (a : Agreed) (tr : List (Entry M)) (t : Nat)
    (ie : IcmpError M)
    (oldCap : row.congestion.mss.val ≤ smssCap cfg net a tr)
    (optionBytes : options = if tsOkNow a (proj tr) then 12 else 0)
    (route : routeOptionFloor net tr = 0) :
    after.congestion.mss.val ≤
      smssCap cfg net a (tr ++ [.icmp t ie, .wire (.pathMtuReduced t (room - ip))]) := by
  obtain ⟨_, _, cmss, _, _, _, readMss, _, _, _, _, _, _, shape⟩ := write
  rw [smssCap_append_icmp_path_reduction, shape]
  change cmss.val ≤ _
  rw [readMss, optionBytes, route, Nat.sub_zero, fixedHeaderLen]
  omega

end TcpLayerTopHandshakeIcmpSpecs

#print axioms TcpLayerTopHandshakeIcmpSpecs.path_mtu_below_floor
