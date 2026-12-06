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
  unfold icmp.plateau_below
  repeat (first | exact ⟨_, rfl⟩ | split)

theorem min64_readback (a b result : U64) (run : seq.min64 a b = ok result) :
    result = if a < b then a else b := by
  unfold seq.min64 at run
  split at run <;> rename_i branch
  · rw [ite_eq_left branch]
    exact (TcpLayerScoreboard.ok_inj run).symm
  · rw [ite_eq_right branch]
    exact (TcpLayerScoreboard.ok_inj run).symm

/-- The pre-data path reduction also caps the initial congestion window: in
SYN-RECEIVED and at SND.UNA = ISS (no data sent before our SYN is acknowledged,
`icmp.rs` `path_mtu`, RFC 5681 section 3.1). -/
def PathMtuWindow {B E : Type} (row : conn.Conn B E) (mss cwnd : U64) : Prop :=
  ((row.state = .SynReceived ∨ row.send.una = row.send.iss) ∧ mss < row.congestion.mss →
    (row.congestion.cwnd.val ≤ row.congestion.mss.val →
      cwnd.val = min row.congestion.cwnd.val mss.val) ∧
    (row.congestion.mss.val < row.congestion.cwnd.val →
      cwnd.val = min row.congestion.cwnd.val (initialWindow mss.val))) ∧
  (¬ ((row.state = .SynReceived ∨ row.send.una = row.send.iss) ∧ mss < row.congestion.mss) →
    cwnd = row.congestion.cwnd)

/-- Reducing the path MSS can only reduce the current window. -/
theorem PathMtuWindow.cwnd_le {B E : Type} {row : conn.Conn B E} {mss cwnd : U64}
    (w : PathMtuWindow row mss cwnd) : cwnd.val ≤ row.congestion.cwnd.val := by
  by_cases lowering : (row.state = .SynReceived ∨ row.send.una = row.send.iss) ∧
      mss < row.congestion.mss
  · by_cases one : row.congestion.cwnd.val ≤ row.congestion.mss.val
    · rw [(w.1 lowering).1 one]; exact Nat.min_le_left _ _
    · rw [(w.1 lowering).2 (Nat.lt_of_not_le one)]; exact Nat.min_le_left _ _
  · exact Nat.le_of_eq (congrArg UScalar.val (w.2 lowering))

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
  · have w1 := w.1 ⟨hsr, hlt⟩
    by_cases hc : row.congestion.cwnd.val ≤ row.congestion.mss.val
    · have e := w1.1 hc
      have hm : min row.congestion.cwnd.val mss.val ≤ mss.val := Nat.min_le_right _ _
      refine ⟨?_, fun _ => ?_⟩
      · rw [e]; exact Nat.le_trans hm (le_iw _)
      · rw [e]; exact hm
    · have e := w1.2 (Nat.lt_of_not_le hc)
      refine ⟨?_, fun h => absurd h hc⟩
      rw [e]; exact Nat.min_le_right _ _
  · have e := w.2 (fun h => hlt h.2)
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
  · have w1 := w.1 ⟨hsr, hlt⟩
    refine Classical.byContradiction fun hc => ?_
    have e := w1.2 (Nat.lt_of_not_le hc)
    have hp := lt_iw _ (hpos hlt)
    rw [e] at hsmall
    omega
  · have e := w.2 (fun h => hlt h.2)
    have heq : mss.val = row.congestion.mss.val := by omega
    rw [e] at hsmall
    omega

/-- A window above one SMSS stays above the new SMSS across the path MSS update: a lowered SMSS
with the window following it gives `min cwnd (initialWindow mss)`, above `mss` for `0 < mss`;
otherwise the window is kept and the SMSS does not grow. -/
theorem PathMtuWindow.wide_of_wide {B E : Type} {row : conn.Conn B E} {mss cwnd : U64}
    (w : PathMtuWindow row mss cwnd) (hle : mss.val ≤ row.congestion.mss.val)
    (hpos : mss.val < row.congestion.mss.val → 0 < mss.val)
    (wide : row.congestion.mss.val < row.congestion.cwnd.val) : mss.val < cwnd.val := by
  have lt_iw : ∀ m : Nat, 0 < m → m < initialWindow m := by
    intro m hm
    unfold initialWindow initialWindowSegments
    split
    · omega
    · split <;> omega
  by_cases lowering : (row.state = .SynReceived ∨ row.send.una = row.send.iss) ∧
      mss < row.congestion.mss
  · have e := (w.1 lowering).2 wide
    have hlt : mss.val < row.congestion.mss.val := lowering.2
    have hp := lt_iw _ (hpos hlt)
    rw [e]
    omega
  · rw [w.2 lowering]
    omega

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
  (unfold icmp.plateau_below at run; rewrite [icmp.MTU_MIN_V4_eq] at run)
  split_ifs at run <;> simp only [ok.injEq] at run <;> subst run <;> scalar_tac

/-- A report below the family floor preserves the whole native row. -/
theorem path_mtu_below_floor {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (mtu : U32) (total ihl : U16)
    (below : if quotedNetworkIpv6 row.ends.network then mtu < icmp.MTU_MIN_V6
      else mtu ≠ 0#u32 ∧ mtu < icmp.MTU_MIN_V4) :
    icmp.Conn.path_mtu bR bM eR eM row mtu total ihl = ok row := by
  have normalize (network : fictionet_proto_tcp.segment.Network) (stamps : conn.Stamps)
      (net : row.ends.network = network) (ts : row.agreed.stamps = stamps) :
      ({ row with incarnation.ends := { row.ends with network := network }, incarnation.agreed := { row.agreed with stamps := stamps } } : conn.Conn B E) = row := by
    subst net
    subst ts
    rfl
  unfold icmp.Conn.path_mtu
  cases family : row.ends.network with
  | V6 src dst =>
    have small : mtu < icmp.MTU_MIN_V6 := by simpa only [family, quotedNetworkIpv6, ↓reduceIte] using below
    cases stamps : row.agreed.stamps <;>
      simp only [bind_ok, uncurry_apply_pair, ↓reduceIte, small, normalize _ _ family stamps]
  | V4 src dst =>
    have rejected : mtu ≠ 0#u32 ∧ mtu < icmp.MTU_MIN_V4 := by
      simpa only [family, quotedNetworkIpv6, Bool.false_eq_true, ↓reduceIte] using below
    cases stamps : row.agreed.stamps <;>
      simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte,
        rejected.1, rejected.2, normalize _ _ family stamps]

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
