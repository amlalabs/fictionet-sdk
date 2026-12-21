import FictionetLayerTcp
import Library
import ReceiveBufferProofs
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Effect.Icmp.FlooredPathMss

/-! # `Conn::path_mtu`, the one place proofs read it

`path_mtu` takes a path MTU reported for the connection's path. The MTU is
the one the notice gives (`PathReported.given`), or for an old router's IPv4
notice with Next-Hop MTU 0 the RFC 1191 section 7 plateau below the quoted
datagram's Total Length (`PathReported.plateau`); such a notice quoting no
Total Length reports nothing (`PathReported.unquoted`). An MTU below the IP
version's smallest (68 over IPv4, 1280 over IPv6), or one with no room for
the IP and TCP headers and the options every segment carries, leaves the
row as it was. Otherwise the path MSS and the send MSS are lowered to what
the MTU leaves, the path MSS never below what 552 leaves over IPv4 (512,
`flooredPathMss`; lowered only; a lowered send MSS owes a segment), and the
congestion state follows the new SMSS (`PathWindow`): kept when the SMSS is
not lowered; before any data is sent (SYN-RECEIVED, or SND.UNA = ISS) the
initial window of `Congestion::lowered_before_data`; after our SYN is
acknowledged and before any data is (SND.UNA = ISS + 1) the window of
`Congestion::lowered_after_syn`, the same number of segments; otherwise only
the SMSS.

`path_mtu_effect` states a run as `PathMtuRun`. It is the only proof that
unfolds `icmp.Conn.path_mtu`. Read a run with
`cases (path_mtu_effect …).mp h with | unreported … | belowFloor … | noRoom … | written … => …`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- Whether the row's connection is over IPv6. -/
def pathV6 (self : conn.Conn B E) : Bool :=
  match self.incarnation.ends.network with
  | .V4 _ _ => false
  | .V6 _ _ => true

/-- The IP header the row's segments carry: 20 octets over IPv4, 40 over IPv6. -/
def pathIpLen (self : conn.Conn B E) : U64 := if pathV6 self then 40#u64 else 20#u64

/-- The smallest MTU the row's IP version allows. -/
def pathFloor (self : conn.Conn B E) : U32 :=
  if pathV6 self then icmp.MTU_MIN_V6 else icmp.MTU_MIN_V4

/-- The TCP options every segment carries: the Timestamps option once agreed. -/
def pathOptions (self : conn.Conn B E) : U64 :=
  match self.incarnation.agreed.stamps with
  | .Off => 0#u64
  | .On => arrive.TIMESTAMPS_LEN

/-- The IPv4 datagram length an old router's notice is read against (RFC 1191
section 5): the quoted Total Length `total`, less the quoted IP header `ihl`
when the datagram was not smaller than the current path MTU estimate, the
current path MSS `current` with the IPv4 and TCP headers. -/
def pathQuotedLength (current : U64) (total ihl : U16) : U64 :=
  if core.num.U64.saturating_add current 40#u64 ≤ core.convert.num.FromU64U16.from total then
    core.num.U64.saturating_sub (core.convert.num.FromU64U16.from total)
      (core.convert.num.FromU64U16.from ihl)
  else core.convert.num.FromU64U16.from total

/-- Whether no data has gone out before our SYN is acknowledged: in
SYN-RECEIVED, or at SND.UNA = ISS. -/
def pathBeforeData (self : conn.Conn B E) : Prop :=
  self.incarnation.state = .SynReceived ∨ self.incarnation.send.una = self.incarnation.send.iss

/-- The MTU a notice reports, if any. -/
inductive PathReported (self : conn.Conn B E) (mtu : U32) (total ihl : U16) : Option U32 → Prop
  /-- An IPv6 Packet Too Big, or an IPv4 Fragmentation Needed with a Next-Hop
  MTU: that MTU. -/
  | given (direct : pathV6 self = true ∨ mtu ≠ 0#u32) : PathReported self mtu total ihl (some mtu)
  /-- An old router's IPv4 notice (Next-Hop MTU 0) quoting no Total Length:
  nothing. -/
  | unquoted (v4 : pathV6 self = false) (zero : mtu = 0#u32) (noTotal : total = 0#u16) :
      PathReported self mtu total ihl none
  /-- An old router's IPv4 notice quoting a Total Length: the plateau below the
  quoted length. -/
  | plateau {current : U64} {r : U32} (v4 : pathV6 self = false) (zero : mtu = 0#u32)
      (quoted : total ≠ 0#u16)
      (currentMss : seq.min64 self.incarnation.send_cold.path_mss
        (core.num.U64.saturating_add self.incarnation.agreed.send_mss (pathOptions self)) = ok current)
      (plateauBelow : icmp.plateau_below (pathQuotedLength current total ihl) = ok r) :
      PathReported self mtu total ihl (some r)

/-- The congestion state after the SMSS the reported MTU leaves, `mss`. -/
inductive PathWindow (self : conn.Conn B E) (mss : U64) : congestion.Congestion → Prop
  /-- The SMSS is not lowered: kept. -/
  | kept (notBelow : ¬ mss < self.incarnation.congestion.mss) :
      PathWindow self mss self.incarnation.congestion
  /-- The SMSS is lowered before any data is sent: the initial window follows it. -/
  | beforeData {c : congestion.Congestion} (below : mss < self.incarnation.congestion.mss)
      (before : pathBeforeData self)
      (lowered : congestion.Congestion.lowered_before_data self.incarnation.congestion mss = ok c) :
      PathWindow self mss c
  /-- The SMSS is lowered after our SYN is acknowledged and before any data is
  (SND.UNA = ISS + 1): the window keeps its number of segments. -/
  | afterSyn {c : congestion.Congestion} (below : mss < self.incarnation.congestion.mss)
      (after : ¬ pathBeforeData self)
      (synAcked : self.incarnation.send.una = core.num.U64.saturating_add self.incarnation.send.iss 1#u64)
      (lowered : congestion.Congestion.lowered_after_syn self.incarnation.congestion mss = ok c) :
      PathWindow self mss c
  /-- The SMSS is lowered once data is acknowledged: only the SMSS. -/
  | afterData (below : mss < self.incarnation.congestion.mss) (after : ¬ pathBeforeData self)
      (dataAcked : self.incarnation.send.una ≠
        core.num.U64.saturating_add self.incarnation.send.iss 1#u64) :
      PathWindow self mss { self.incarnation.congestion with mss }

/-- The row after a written MTU: path MSS `rawMss` and send MSS `mss` (each
lowered only; a lowered send MSS owes a segment), congestion state `c`. -/
def pathWritten (self : conn.Conn B E) (rawMss mss : U64) (c : congestion.Congestion) :
    conn.Conn B E :=
  { self with
    incarnation := { self.incarnation with
      agreed := { self.incarnation.agreed with
        send_mss := if mss < self.incarnation.agreed.send_mss then mss
          else self.incarnation.agreed.send_mss }
      congestion := c
      send_cold := { self.incarnation.send_cold with
        path_mss := if rawMss < self.incarnation.send_cold.path_mss then rawMss
          else self.incarnation.send_cold.path_mss } }
    owes := if mss < self.incarnation.agreed.send_mss then true else self.owes }

/-- A path update lowers the effective send MSS to the new allowance. -/
theorem pathWritten_send_mss_val
    (self : conn.Conn B E) (rawMss mss : U64) (cg : congestion.Congestion) :
    (pathWritten self rawMss mss cg).incarnation.agreed.send_mss.val =
      min mss.val self.incarnation.agreed.send_mss.val := by
  unfold pathWritten
  dsimp only
  split_ifs with smaller
  · exact (Nat.min_eq_left (le_of_lt ((UScalar.lt_equiv _ _).mp smaller))).symm
  · have lower : self.incarnation.agreed.send_mss.val ≤ mss.val := by
      have notLower : ¬ mss.val < self.incarnation.agreed.send_mss.val :=
        fun h => smaller ((UScalar.lt_equiv _ _).mpr h)
      exact Nat.le_of_not_gt notLower
    exact (Nat.min_eq_right lower).symm

/-- What a run of `path_mtu` left the row as. -/
inductive PathMtuRun (self : conn.Conn B E) (mtu : U32) (total ihl : U16) : conn.Conn B E → Prop
  /-- The notice reports no MTU: the row as it was. -/
  | unreported (reported : PathReported self mtu total ihl none) : PathMtuRun self mtu total ihl self
  /-- The MTU is below the IP version's smallest: the row as it was. -/
  | belowFloor {r : U32} (reported : PathReported self mtu total ihl (some r))
      (below : r < pathFloor self) : PathMtuRun self mtu total ihl self
  /-- The MTU has no room for the headers and options: the row as it was. -/
  | noRoom {r : U32} (reported : PathReported self mtu total ihl (some r))
      (atFloor : ¬ r < pathFloor self)
      (full : r.val ≤ (pathIpLen self).val + 20 + (pathOptions self).val) :
      PathMtuRun self mtu total ihl self
  /-- The MTU is written: path MSS `rawMss`, send MSS `mss`. -/
  | written {r : U32} {rawMss mss : U64} {c : congestion.Congestion}
      (reported : PathReported self mtu total ihl (some r))
      (atFloor : ¬ r < pathFloor self)
      (room : (pathIpLen self).val + 20 + (pathOptions self).val < r.val)
      (rawMssVal : rawMss.val = max (r.val - (pathIpLen self).val - 20) 512)
      (mssVal : mss.val = rawMss.val - (pathOptions self).val)
      (window : PathWindow self mss c) :
      PathMtuRun self mtu total ihl (pathWritten self rawMss mss c)

theorem pathIpLen_val_le (self : conn.Conn B E) : (pathIpLen self).val ≤ 40 := by
  unfold pathIpLen; split <;> decide

theorem pathOptions_val_le (self : conn.Conn B E) : (pathOptions self).val ≤ 12 := by
  unfold pathOptions; split
  · decide
  · rw [arrive.TIMESTAMPS_LEN_val]

/-- Whether a state is SYN-RECEIVED, as a flag. -/
private def synReceivedFlag : conn.State → Bool
  | .SynReceived => true
  | _ => false

/-- The IP and TCP headers: 40 octets over IPv4, 60 over IPv6. -/
private def pathHeaders (self : conn.Conn B E) : U64 := if pathV6 self then 60#u64 else 40#u64

private theorem headers_eq (self : conn.Conn B E) :
    pathIpLen self + 20#u64 = ok (pathHeaders self) := by
  unfold pathIpLen pathHeaders
  split
  · obtain ⟨z, run, value⟩ := Library.ok_of_spec (UScalar.add_spec (x := 40#u64) (y := 20#u64)
      (by scalar_tac))
    have sixty : z = 60#u64 := UScalar.eq_of_val_eq (by scalar_tac)
    rw [run, sixty]
  · obtain ⟨z, run, value⟩ := Library.ok_of_spec (UScalar.add_spec (x := 20#u64) (y := 20#u64)
      (by scalar_tac))
    have forty : z = 40#u64 := UScalar.eq_of_val_eq (by scalar_tac)
    rw [run, forty]

private theorem headers_val (self : conn.Conn B E) :
    (pathHeaders self).val = (pathIpLen self).val + 20 := by
  unfold pathHeaders pathIpLen; split <;> rfl

private theorem corrected_eq (current : U64) (total ihl : U16) :
    (if core.convert.num.FromU64U16.from total ≥ core.num.U64.saturating_add current 40#u64
      then ok (core.num.U64.saturating_sub (core.convert.num.FromU64U16.from total)
        (core.convert.num.FromU64U16.from ihl))
      else ok (core.convert.num.FromU64U16.from total) : Result U64) =
      ok (pathQuotedLength current total ihl) := by
  unfold pathQuotedLength; split <;> rfl

/-- Direct effect of the generated `icmp.Conn.lower_send_mss`. -/
private theorem lower_send_mss_effect (self : conn.Conn B E) (rawMss : U64) (result : conn.Conn B E)
    (rawGe : (pathOptions self).val ≤ rawMss.val) :
    icmp.Conn.lower_send_mss iR iM eR eM self rawMss (pathOptions self) = ok result ↔
      ∃ mss : U64, ∃ c : congestion.Congestion,
        mss.val = rawMss.val - (pathOptions self).val ∧
        PathWindow self mss c ∧ result = pathWritten self rawMss mss c := by
  obtain ⟨mss, hmss, hmssv⟩ := Library.ok_of_spec (UScalar.sub_spec
    (x := rawMss) (y := pathOptions self) (by scalar_tac))
  have mssRead : mss.val = rawMss.val - (pathOptions self).val := by scalar_tac
  have pathMss : (if rawMss < self.incarnation.send_cold.path_mss then ok rawMss
      else ok self.incarnation.send_cold.path_mss : Result U64) =
      ok (if rawMss < self.incarnation.send_cold.path_mss then rawMss
        else self.incarnation.send_cold.path_mss) := by
    split <;> rfl
  have sendMss : (if mss < self.incarnation.agreed.send_mss then ok (mss, true)
      else ok (self.incarnation.agreed.send_mss, self.owes) : Result (U64 × Bool)) =
      ok (if mss < self.incarnation.agreed.send_mss then mss else self.incarnation.agreed.send_mss,
        if mss < self.incarnation.agreed.send_mss then true else self.owes) := by
    split <;> rfl
  have flag : ((synReceivedFlag self.incarnation.state ||
      decide (self.incarnation.send.una = self.incarnation.send.iss)) = true) ↔
      pathBeforeData self := by
    unfold pathBeforeData
    cases self.incarnation.state <;> simp [synReceivedFlag]
  unfold icmp.Conn.lower_send_mss
  rw [pathMss, bind_ok, hmss, bind_ok, sendMss, bind_ok]
  simp only [uncurry_apply_pair]
  constructor
  · intro h
    by_cases below : mss < self.incarnation.congestion.mss
    · rw [ite_eq_left below] at h
      have hst : (match self.incarnation.state with
        | conn.State.Closed => ok (conn.State.Closed, false)
        | conn.State.Listen => ok (conn.State.Listen, false)
        | conn.State.SynSent => ok (conn.State.SynSent, false)
        | conn.State.SynReceived => ok (conn.State.SynReceived, true)
        | conn.State.Established => ok (conn.State.Established, false)
        | conn.State.FinWait1 => ok (conn.State.FinWait1, false)
        | conn.State.FinWait2 => ok (conn.State.FinWait2, false)
        | conn.State.CloseWait => ok (conn.State.CloseWait, false)
        | conn.State.Closing => ok (conn.State.Closing, false)
        | conn.State.LastAck => ok (conn.State.LastAck, false)
        | conn.State.TimeWait => ok (conn.State.TimeWait, false)) =
          ok (self.incarnation.state, synReceivedFlag self.incarnation.state) := by
        cases self.incarnation.state <;> rfl
      obtain ⟨⟨s, b1⟩, hs, h⟩ := ReceiveBufferProofs.bind_ok_inv h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (hs.symm.trans hst))
      simp only [uncurry_apply_pair] at h
      by_cases before : pathBeforeData self
      · rw [ite_eq_left (flag.mpr before)] at h
        obtain ⟨c, lowered, h⟩ := ReceiveBufferProofs.bind_ok_inv h
        exact ⟨mss, c, mssRead, .beforeData below before lowered, (Result.ok_injective h).symm⟩
      · rw [ite_eq_right (fun f => before (flag.mp f))] at h
        simp only [lift, bind_ok] at h
        by_cases synAcked : self.incarnation.send.una =
            core.num.U64.saturating_add self.incarnation.send.iss 1#u64
        · rw [ite_eq_left synAcked] at h
          obtain ⟨c, lowered, h⟩ := ReceiveBufferProofs.bind_ok_inv h
          exact ⟨mss, c, mssRead, .afterSyn below before synAcked lowered,
            (Result.ok_injective h).symm⟩
        · rw [ite_eq_right synAcked] at h
          exact ⟨mss, _, mssRead, .afterData below before synAcked, (Result.ok_injective h).symm⟩
    · rw [ite_eq_right below] at h
      exact ⟨mss, _, mssRead, .kept below, (Result.ok_injective h).symm⟩
  · rintro ⟨mss', c, mssVal, window, rfl⟩
    have sameMss : mss' = mss := UScalar.eq_of_val_eq (by rw [mssVal, mssRead])
    subst sameMss
    cases window with
    | kept notBelow =>
      rw [ite_eq_right notBelow]; rfl
    | beforeData below before lowered =>
      rw [ite_eq_left below]
      refine (congrArg (Std.bind · _) (show _ = ok (self.incarnation.state,
        synReceivedFlag self.incarnation.state) by cases self.incarnation.state <;> rfl)).trans ?_
      simp only [bind_ok, uncurry_apply_pair, ite_eq_left (flag.mpr before), lowered]
      rfl
    | afterSyn below after synAcked lowered =>
      rw [ite_eq_left below]
      refine (congrArg (Std.bind · _) (show _ = ok (self.incarnation.state,
        synReceivedFlag self.incarnation.state) by cases self.incarnation.state <;> rfl)).trans ?_
      simp only [bind_ok, uncurry_apply_pair, ite_eq_right (fun f => after (flag.mp f)), lift,
        ite_eq_left synAcked, lowered]
      rfl
    | afterData below after dataAcked =>
      rw [ite_eq_left below]
      refine (congrArg (Std.bind · _) (show _ = ok (self.incarnation.state,
        synReceivedFlag self.incarnation.state) by cases self.incarnation.state <;> rfl)).trans ?_
      simp only [bind_ok, uncurry_apply_pair, ite_eq_right (fun f => after (flag.mp f)), lift,
        ite_eq_right dataAcked]
      rfl

/-- `path_mtu`, stated once: a run leaves the row as `after` exactly when
`PathMtuRun` says so. -/
theorem path_mtu_effect (self : conn.Conn B E) (mtu : U32) (total ihl : U16) (after : conn.Conn B E) :
    icmp.Conn.path_mtu iR iM eR eM self mtu total ihl = ok after ↔ PathMtuRun self mtu total ihl after := by
  have ipLe := pathIpLen_val_le self
  have optLe := pathOptions_val_le self
  obtain ⟨full, fullRun, fullVal'⟩ := Library.ok_of_spec (UScalar.add_spec
    (x := pathHeaders self) (y := pathOptions self) (by have := headers_val self; scalar_tac))
  have fullVal : full.val = (pathIpLen self).val + 20 + (pathOptions self).val := by
    rw [fullVal', headers_val]
  have roomVal (r : U32) : (core.convert.num.FromU64U32.from r).val = r.val :=
    core.convert.num.FromU64U32.from_val_eq r
  have headEq : icmp.Conn.path_mtu iR iM eR eM self mtu total ihl = ok after ↔
      (if pathV6 self then
        if mtu < pathFloor self then ok self
        else if mtu < pathFloor self then ok self
        else
          if core.convert.num.FromU64U32.from mtu ≤ full then ok self
          else do
            let i2 ← core.convert.num.FromU64U32.from mtu - pathIpLen self
            let i3 ← i2 - 20#u64
            let raw_mss ← icmp.floored_path_mss i3
            icmp.Conn.lower_send_mss iR iM eR eM self raw_mss (pathOptions self)
       else
        if mtu = 0#u32 then
          if total = 0#u16 then ok self
          else do
            let cur_raw ← seq.min64 self.incarnation.send_cold.path_mss
              (core.num.U64.saturating_add self.incarnation.agreed.send_mss (pathOptions self))
            let reported ← icmp.plateau_below (pathQuotedLength cur_raw total ihl)
            if reported < pathFloor self then ok self
            else
              if core.convert.num.FromU64U32.from reported ≤ full then ok self
              else do
                let i3 ← core.convert.num.FromU64U32.from reported - pathIpLen self
                let i4 ← i3 - 20#u64
                let raw_mss ← icmp.floored_path_mss i4
                icmp.Conn.lower_send_mss iR iM eR eM self raw_mss (pathOptions self)
        else
          if mtu < pathFloor self then ok self
          else
            if core.convert.num.FromU64U32.from mtu ≤ full then ok self
            else do
              let i2 ← core.convert.num.FromU64U32.from mtu - pathIpLen self
              let i3 ← i2 - 20#u64
              let raw_mss ← icmp.floored_path_mss i3
              icmp.Conn.lower_send_mss iR iM eR eM self raw_mss (pathOptions self)) = ok after := by
    unfold icmp.Conn.path_mtu
    have hnet : (match self.incarnation.ends.network with
      | fictionet_proto_tcp.segment.Network.V4 _ _ => ok (self.incarnation.ends.network, false)
      | fictionet_proto_tcp.segment.Network.V6 _ _ => ok (self.incarnation.ends.network, true)) =
        ok (self.incarnation.ends.network, pathV6 self) := by
      unfold pathV6; split <;> rfl
    have hst : (match self.incarnation.agreed.stamps with
      | conn.Stamps.Off => ok (conn.Stamps.Off, 0#u64)
      | conn.Stamps.On => ok (conn.Stamps.On, arrive.TIMESTAMPS_LEN)) =
        ok (self.incarnation.agreed.stamps, pathOptions self) := by
      unfold pathOptions; split <;> rename_i h <;> rw [h]
    have hip : (if pathV6 self then ok (40#u64, icmp.MTU_MIN_V6) else ok (20#u64, icmp.MTU_MIN_V4) :
        Result (U64 × U32)) = ok (pathIpLen self, pathFloor self) := by
      unfold pathIpLen pathFloor; split <;> rfl
    refine Iff.of_eq (congrArg (· = ok after) ?_)
    refine (congrArg (Std.bind · _) hnet).trans ?_
    simp only [bind_ok, uncurry_apply_pair]
    refine (congrArg (Std.bind · _) hip).trans ?_
    simp only [bind_ok, uncurry_apply_pair]
    refine (congrArg (Std.bind · _) hst).trans ?_
    simp only [bind_ok, uncurry_apply_pair, lift, headers_eq, fullRun]
    cases hv6 : pathV6 self
    · simp only [Bool.false_eq_true, ↓reduceIte]
      split
      · split
        · rfl
        · apply congrArg (Std.bind _)
          funext cur_raw
          have h40 : pathHeaders self = 40#u64 := by simp only [pathHeaders, hv6]; rfl
          rw [h40, corrected_eq, bind_ok]
      · rfl
    · simp only [↓reduceIte]
  rw [headEq]
  have notV6 : pathV6 self = false → ¬ pathV6 self = true := fun v4 h => by rw [v4] at h; cases h
  constructor
  · intro h
    cases v6 : pathV6 self
    case' false =>
      rw [ite_eq_right (notV6 v6)] at h
      by_cases zero : mtu = 0#u32
      case' pos =>
        rw [ite_eq_left zero] at h
        by_cases noTotal : total = 0#u16
        case pos =>
          rw [ite_eq_left noTotal] at h
          rw [← Result.ok_injective h]
          exact .unreported (.unquoted v6 zero noTotal)
        case' neg =>
          rw [ite_eq_right noTotal] at h
          obtain ⟨cur, current, h⟩ := ReceiveBufferProofs.bind_ok_inv h
          obtain ⟨r, plateau, h⟩ := ReceiveBufferProofs.bind_ok_inv h
          have reported : PathReported self mtu total ihl (some r) :=
            .plateau v6 zero noTotal current plateau
          by_cases below : r < pathFloor self
          case pos =>
            rw [ite_eq_left below] at h
            rw [← Result.ok_injective h]
            exact .belowFloor reported below
          case' neg => rw [ite_eq_right below] at h
      case' neg =>
        rw [ite_eq_right zero] at h
        have reported : PathReported self mtu total ihl (some mtu) := .given (Or.inr zero)
        by_cases below : mtu < pathFloor self
        case pos =>
          rw [ite_eq_left below] at h
          rw [← Result.ok_injective h]
          exact .belowFloor reported below
        case' neg =>
          rw [ite_eq_right below] at h
          generalize hrm : mtu = r at reported below h
    case' true =>
      rw [ite_eq_left v6] at h
      have reported : PathReported self mtu total ihl (some mtu) := .given (Or.inl v6)
      by_cases below : mtu < pathFloor self
      case pos =>
        rw [ite_eq_left below] at h
        rw [← Result.ok_injective h]
        exact .belowFloor reported below
      case' neg =>
        rw [ite_eq_right below, ite_eq_right below] at h
        generalize hrm : mtu = r at reported below h
    all_goals
      by_cases full' : r.val ≤ (pathIpLen self).val + 20 + (pathOptions self).val
      · have le : core.convert.num.FromU64U32.from r ≤ full := by
          have := roomVal r; scalar_tac
        rw [ite_eq_left le] at h
        rw [← Result.ok_injective h]
        exact .noRoom reported below full'
      · have room : (pathIpLen self).val + 20 + (pathOptions self).val < r.val := by omega
        have notLe : ¬ core.convert.num.FromU64U32.from r ≤ full := by
          have := roomVal r; scalar_tac
        rw [ite_eq_right notLe] at h
        obtain ⟨i2, hi2, hi2v⟩ := Library.ok_of_spec (UScalar.sub_spec
          (x := core.convert.num.FromU64U32.from r) (y := pathIpLen self)
          (by have := roomVal r; scalar_tac))
        obtain ⟨i3, hi3, hi3v⟩ := Library.ok_of_spec (UScalar.sub_spec
          (x := i2) (y := 20#u64) (by have := roomVal r; scalar_tac))
        have hraw := floored_path_mss_eq i3
        have rawGe : 512 ≤ (flooredPathMss i3).val := by
          rw [flooredPathMss_val]; exact Nat.le_max_right _ _
        have rawRead : (flooredPathMss i3).val = max (r.val - (pathIpLen self).val - 20) 512 := by
          rw [flooredPathMss_val]; have := roomVal r; scalar_tac
        rw [hi2, bind_ok, hi3, bind_ok, hraw, bind_ok] at h
        obtain ⟨mss, c, mssRead, window, rfl⟩ :=
          (lower_send_mss_effect iR iM eR eM self (flooredPathMss i3) after (by omega)).mp h
        exact .written reported below room rawRead mssRead window
  · intro run
    cases run with
    | unreported reported =>
      cases reported with
      | unquoted v4 zero noTotal =>
        rw [ite_eq_right (notV6 v4), ite_eq_left zero, ite_eq_left noTotal]
    | belowFloor reported below =>
      cases reported with
      | given direct =>
        by_cases v6 : pathV6 self = true
        · rw [ite_eq_left v6, ite_eq_left below]
        · have nonzero : mtu ≠ 0#u32 := direct.resolve_left v6
          rw [ite_eq_right v6, ite_eq_right nonzero, ite_eq_left below]
      | plateau v4 zero quoted currentMss plateau =>
        rw [ite_eq_right (notV6 v4), ite_eq_left zero, ite_eq_right quoted, currentMss, bind_ok,
          plateau, bind_ok, ite_eq_left below]
    | noRoom reported atFloor full' =>
      rename_i r
      have le : core.convert.num.FromU64U32.from r ≤ full := by
        have : (core.convert.num.FromU64U32.from r).val ≤ full.val := by rw [roomVal, fullVal]; exact full'
        exact this
      cases reported with
      | given direct =>
        by_cases v6 : pathV6 self = true
        · rw [ite_eq_left v6, ite_eq_right atFloor, ite_eq_right atFloor, ite_eq_left le]
        · have nonzero : mtu ≠ 0#u32 := direct.resolve_left v6
          rw [ite_eq_right v6, ite_eq_right nonzero, ite_eq_right atFloor, ite_eq_left le]
      | plateau v4 zero quoted currentMss plateau =>
        rw [ite_eq_right (notV6 v4), ite_eq_left zero, ite_eq_right quoted, currentMss, bind_ok,
          plateau, bind_ok, ite_eq_right atFloor, ite_eq_left le]
    | written reported atFloor room rawVal mssVal window =>
      rename_i r rawMss mss c
      have notLe : ¬ core.convert.num.FromU64U32.from r ≤ full := by
        have := roomVal r; scalar_tac
      have finish : (do
          let i2 ← core.convert.num.FromU64U32.from r - pathIpLen self
          let i3 ← i2 - 20#u64
          let raw_mss ← icmp.floored_path_mss i3
          icmp.Conn.lower_send_mss iR iM eR eM self raw_mss (pathOptions self)) =
          ok (pathWritten self rawMss mss c) := by
        obtain ⟨i2, hi2, hi2v⟩ := Library.ok_of_spec (UScalar.sub_spec
          (x := core.convert.num.FromU64U32.from r) (y := pathIpLen self)
          (by have := roomVal r; scalar_tac))
        obtain ⟨i3, hi3, hi3v⟩ := Library.ok_of_spec (UScalar.sub_spec
          (x := i2) (y := 20#u64) (by have := roomVal r; scalar_tac))
        have hraw := floored_path_mss_eq i3
        have rawGe : 512 ≤ (flooredPathMss i3).val := by
          rw [flooredPathMss_val]; exact Nat.le_max_right _ _
        have rawRead : (flooredPathMss i3).val = max (r.val - (pathIpLen self).val - 20) 512 := by
          rw [flooredPathMss_val]; have := roomVal r; scalar_tac
        have sameRaw : rawMss = flooredPathMss i3 := UScalar.eq_of_val_eq (by rw [rawVal, rawRead])
        subst sameRaw
        rw [hi2, bind_ok, hi3, bind_ok, hraw, bind_ok]
        exact (lower_send_mss_effect iR iM eR eM self (flooredPathMss i3) _ (by omega)).mpr
          ⟨mss, c, mssVal, window, rfl⟩
      cases reported with
      | given direct =>
        by_cases v6 : pathV6 self = true
        · rw [ite_eq_left v6, ite_eq_right atFloor, ite_eq_right atFloor, ite_eq_right notLe]
          exact finish
        · have nonzero : mtu ≠ 0#u32 := direct.resolve_left v6
          rw [ite_eq_right v6, ite_eq_right nonzero, ite_eq_right atFloor, ite_eq_right notLe]
          exact finish
      | plateau v4 zero quoted currentMss plateau =>
        rw [ite_eq_right (notV6 v4), ite_eq_left zero, ite_eq_right quoted, currentMss, bind_ok,
          plateau, bind_ok, ite_eq_right atFloor, ite_eq_right notLe]
        exact finish

end TcpEffect
