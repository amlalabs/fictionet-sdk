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

/-! The body, read piece by piece. `pathBody` is `path_mtu`'s body with its
three `match`es as calls (`path_mtu_body`, by `rfl`), so each can be rewritten
by name. -/

private def pathNetworkRead (self : conn.Conn B E) :
    Result (fictionet_proto_tcp.segment.Network × Bool) :=
  match self.incarnation.ends.network with
  | fictionet_proto_tcp.segment.Network.V4 _ _ => ok (self.incarnation.ends.network, false)
  | fictionet_proto_tcp.segment.Network.V6 _ _ => ok (self.incarnation.ends.network, true)

private def pathStampsRead (self : conn.Conn B E) : Result (conn.Stamps × U64) :=
  match self.incarnation.agreed.stamps with
  | conn.Stamps.Off => ok (conn.Stamps.Off, 0#u64)
  | conn.Stamps.On => ok (conn.Stamps.On, arrive.TIMESTAMPS_LEN)

private def pathStateRead (st : conn.State) : Result (conn.State × Bool) :=
  match st with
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
  | conn.State.TimeWait => ok (conn.State.TimeWait, false)

private def keptAs (self : conn.Conn B E) (n : fictionet_proto_tcp.segment.Network)
    (s : conn.Stamps) : conn.Conn B E :=
  { self with
    incarnation := { self.incarnation with
      ends := { self.incarnation.ends with network := n },
      agreed := { self.incarnation.agreed with stamps := s } } }

private def writeTail (self : conn.Conn B E) (n : fictionet_proto_tcp.segment.Network)
    (s : conn.Stamps) (room ip options : U64) : Result (conn.Conn B E) := do
  let i2 ← room - ip
  let i3 ← i2 - 20#u64
  let raw_mss ← icmp.floored_path_mss i3
  let i3 ←
    if raw_mss < self.incarnation.send_cold.path_mss
    then ok raw_mss
    else ok self.incarnation.send_cold.path_mss
  let mss ← raw_mss - options
  let (i4, b) ←
    if mss < self.incarnation.agreed.send_mss
    then ok (mss, true)
    else ok (self.incarnation.agreed.send_mss, self.owes)
  if mss < self.incarnation.congestion.mss
  then
    let (s1, b1) ← pathStateRead self.incarnation.state
    if b1 || (self.incarnation.send.una = self.incarnation.send.iss)
    then
      let c ← congestion.Congestion.lowered_before_data self.incarnation.congestion mss
      ok { self with
        incarnation := { self.incarnation with
          state := s1,
          ends := { self.incarnation.ends with network := n },
          agreed := { self.incarnation.agreed with send_mss := i4, stamps := s },
          congestion := c,
          send_cold := { self.incarnation.send_cold with path_mss := i3 } },
        owes := b }
    else
      let i5 ← lift (core.num.U64.saturating_add self.incarnation.send.iss 1#u64)
      if self.incarnation.send.una = i5
      then
        let c ← congestion.Congestion.lowered_after_syn self.incarnation.congestion mss
        ok { self with
          incarnation := { self.incarnation with
            state := s1,
            ends := { self.incarnation.ends with network := n },
            agreed := { self.incarnation.agreed with send_mss := i4, stamps := s },
            congestion := c,
            send_cold := { self.incarnation.send_cold with path_mss := i3 } },
          owes := b }
      else
        ok { self with
          incarnation := { self.incarnation with
            state := s1,
            ends := { self.incarnation.ends with network := n },
            agreed := { self.incarnation.agreed with send_mss := i4, stamps := s },
            congestion := { self.incarnation.congestion with mss },
            send_cold := { self.incarnation.send_cold with path_mss := i3 } },
          owes := b }
  else
    ok { self with
      incarnation := { self.incarnation with
        ends := { self.incarnation.ends with network := n },
        agreed := { self.incarnation.agreed with send_mss := i4, stamps := s },
        send_cold := { self.incarnation.send_cold with path_mss := i3 } },
      owes := b }

private def pathBody (self : conn.Conn B E) (mtu : U32) (quoted_total_len quoted_ihl_bytes : U16) :
    Result (conn.Conn B E) := do
  let (n, v6) ← pathNetworkRead self
  let (ip, floor) ←
    if v6 then ok (40#u64, icmp.MTU_MIN_V6) else ok (20#u64, icmp.MTU_MIN_V4)
  let (s, options) ← pathStampsRead self
  if v6
  then
    if mtu < floor
    then ok (keptAs self n s)
    else
      if mtu < floor
      then ok (keptAs self n s)
      else
        let room ← lift (core.convert.num.FromU64U32.from mtu)
        let i ← ip + 20#u64
        let i1 ← i + options
        if room <= i1 then ok (keptAs self n s) else writeTail self n s room ip options
  else
    if mtu = 0#u32
    then
      if quoted_total_len = 0#u16
      then ok (keptAs self n s)
      else
        let i ← lift (core.num.U64.saturating_add self.incarnation.agreed.send_mss options)
        let cur_raw ← seq.min64 self.incarnation.send_cold.path_mss i
        let i1 ← ip + 20#u64
        let cur_pmtu ← lift (core.num.U64.saturating_add cur_raw i1)
        let total ← lift (core.convert.num.FromU64U16.from quoted_total_len)
        let corrected ←
          if total >= cur_pmtu
          then
            do
            let i2 ← lift (core.convert.num.FromU64U16.from quoted_ihl_bytes)
            ok (core.num.U64.saturating_sub total i2)
          else ok total
        let reported ← icmp.plateau_below corrected
        if reported < floor
        then ok (keptAs self n s)
        else
          let room ← lift (core.convert.num.FromU64U32.from reported)
          let i2 ← i1 + options
          if room <= i2 then ok (keptAs self n s) else writeTail self n s room ip options
    else
      if mtu < floor
      then ok (keptAs self n s)
      else
        let room ← lift (core.convert.num.FromU64U32.from mtu)
        let i ← ip + 20#u64
        let i1 ← i + options
        if room <= i1 then ok (keptAs self n s) else writeTail self n s room ip options

private theorem path_mtu_body (self : conn.Conn B E) (mtu : U32) (total ihl : U16) :
    icmp.Conn.path_mtu iR iM eR eM self mtu total ihl = pathBody self mtu total ihl := by
  unfold icmp.Conn.path_mtu pathBody writeTail keptAs pathNetworkRead pathStampsRead pathStateRead
  rfl

private theorem network_read (self : conn.Conn B E) :
    pathNetworkRead self = ok (self.incarnation.ends.network, pathV6 self) := by
  unfold pathNetworkRead pathV6; split <;> rfl

private theorem stamps_read (self : conn.Conn B E) :
    pathStampsRead self = ok (self.incarnation.agreed.stamps, pathOptions self) := by
  unfold pathStampsRead pathOptions; split <;> rename_i h <;> rw [h]

/-- Whether a state is SYN-RECEIVED, as a flag. -/
private def synReceivedFlag : conn.State → Bool
  | .SynReceived => true
  | _ => false

private theorem state_read (st : conn.State) :
    pathStateRead st = ok (st, synReceivedFlag st) := by
  cases st <;> rfl

private theorem kept_self (self : conn.Conn B E) :
    keptAs self self.incarnation.ends.network self.incarnation.agreed.stamps = self := rfl

private theorem ip_eq (self : conn.Conn B E) :
    (if pathV6 self then ok (40#u64, icmp.MTU_MIN_V6) else ok (20#u64, icmp.MTU_MIN_V4) :
      Result (U64 × U32)) = ok (pathIpLen self, pathFloor self) := by
  unfold pathIpLen pathFloor; split <;> rfl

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

/-- The write that follows a room for the headers: exactly the rows
`PathWindow` allows. -/
private theorem writeTail_effect (self : conn.Conn B E) (r : U32) (result : conn.Conn B E)
    (room : (pathIpLen self).val + 20 + (pathOptions self).val < r.val) :
    writeTail self self.incarnation.ends.network self.incarnation.agreed.stamps
        (core.convert.num.FromU64U32.from r) (pathIpLen self) (pathOptions self) = ok result ↔
      ∃ rawMss mss : U64, ∃ c : congestion.Congestion,
        rawMss.val = max (r.val - (pathIpLen self).val - 20) 512 ∧
        mss.val = rawMss.val - (pathOptions self).val ∧
        PathWindow self mss c ∧ result = pathWritten self rawMss mss c := by
  have ipLe := pathIpLen_val_le self
  have optLe := pathOptions_val_le self
  have roomVal : (core.convert.num.FromU64U32.from r).val = r.val :=
    core.convert.num.FromU64U32.from_val_eq r
  obtain ⟨i2, hi2, hi2v⟩ := Library.ok_of_spec (UScalar.sub_spec
    (x := core.convert.num.FromU64U32.from r) (y := pathIpLen self) (by scalar_tac))
  obtain ⟨i3, hi3, hi3v⟩ := Library.ok_of_spec (UScalar.sub_spec
    (x := i2) (y := 20#u64) (by scalar_tac))
  have hraw : icmp.floored_path_mss i3 = ok (flooredPathMss i3) := floored_path_mss_eq i3
  have rawRead : (flooredPathMss i3).val = max (r.val - (pathIpLen self).val - 20) 512 := by
    rw [flooredPathMss_val]; scalar_tac
  generalize flooredPathMss i3 = rawMss at hraw rawRead
  obtain ⟨mss, hmss, hmssv⟩ := Library.ok_of_spec (UScalar.sub_spec
    (x := rawMss) (y := pathOptions self)
    (by have : (pathOptions self).val ≤ rawMss.val := by omega
        scalar_tac))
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
  unfold writeTail
  rw [hi2, bind_ok, hi3, bind_ok, hraw, bind_ok, pathMss, bind_ok, hmss, bind_ok, sendMss, bind_ok]
  simp only [uncurry_apply_pair, state_read, bind_ok]
  constructor
  · intro h
    by_cases below : mss < self.incarnation.congestion.mss
    · rw [ite_eq_left below] at h
      by_cases before : pathBeforeData self
      · rw [ite_eq_left (flag.mpr before)] at h
        obtain ⟨c, lowered, h⟩ := ReceiveBufferProofs.bind_ok_inv h
        exact ⟨rawMss, mss, c, rawRead, mssRead, .beforeData below before lowered,
          (Result.ok_injective h).symm⟩
      · rw [ite_eq_right (fun f => before (flag.mp f))] at h
        simp only [lift, bind_ok] at h
        by_cases synAcked : self.incarnation.send.una =
            core.num.U64.saturating_add self.incarnation.send.iss 1#u64
        · rw [ite_eq_left synAcked] at h
          obtain ⟨c, lowered, h⟩ := ReceiveBufferProofs.bind_ok_inv h
          exact ⟨rawMss, mss, c, rawRead, mssRead, .afterSyn below before synAcked lowered,
            (Result.ok_injective h).symm⟩
        · rw [ite_eq_right synAcked] at h
          exact ⟨rawMss, mss, _, rawRead, mssRead, .afterData below before synAcked,
            (Result.ok_injective h).symm⟩
    · rw [ite_eq_right below] at h
      exact ⟨rawMss, mss, _, rawRead, mssRead, .kept below, (Result.ok_injective h).symm⟩
  · rintro ⟨rawMss', mss', c, rawVal, mssVal, window, rfl⟩
    have sameRaw : rawMss' = rawMss := UScalar.eq_of_val_eq (by rw [rawVal, rawRead])
    have sameMss : mss' = mss := UScalar.eq_of_val_eq (by rw [mssVal, mssRead, sameRaw])
    subst sameRaw sameMss
    cases window with
    | kept notBelow =>
      rw [ite_eq_right notBelow]
      rfl
    | beforeData below before lowered =>
      rw [ite_eq_left below, ite_eq_left (flag.mpr before), lowered, bind_ok]
      rfl
    | afterSyn below after synAcked lowered =>
      rw [ite_eq_left below, ite_eq_right (fun f => after (flag.mp f))]
      simp only [lift, bind_ok]
      rw [ite_eq_left synAcked, lowered, bind_ok]
      rfl
    | afterData below after dataAcked =>
      rw [ite_eq_left below, ite_eq_right (fun f => after (flag.mp f))]
      simp only [lift, bind_ok]
      rw [ite_eq_right dataAcked]
      rfl

/-- An MTU `r` at the floor: no room for the headers leaves the row, room
writes it. -/
private theorem tail_effect (self : conn.Conn B E) (r : U32) (full : U64)
    (fullVal : full.val = (pathIpLen self).val + 20 + (pathOptions self).val) (result : conn.Conn B E) :
    (if core.convert.num.FromU64U32.from r ≤ full then ok self
      else writeTail self self.incarnation.ends.network self.incarnation.agreed.stamps
        (core.convert.num.FromU64U32.from r) (pathIpLen self) (pathOptions self)) = ok result ↔
      (r.val ≤ (pathIpLen self).val + 20 + (pathOptions self).val ∧ result = self) ∨
      ((pathIpLen self).val + 20 + (pathOptions self).val < r.val ∧
        ∃ rawMss mss : U64, ∃ c : congestion.Congestion,
          rawMss.val = max (r.val - (pathIpLen self).val - 20) 512 ∧
          mss.val = rawMss.val - (pathOptions self).val ∧
          PathWindow self mss c ∧ result = pathWritten self rawMss mss c) := by
  have roomVal : (core.convert.num.FromU64U32.from r).val = r.val :=
    core.convert.num.FromU64U32.from_val_eq r
  by_cases full' : r.val ≤ (pathIpLen self).val + 20 + (pathOptions self).val
  · have le : core.convert.num.FromU64U32.from r ≤ full := by scalar_tac
    rw [ite_eq_left le]
    constructor
    · intro h; exact Or.inl ⟨full', (Result.ok_injective h).symm⟩
    · rintro (⟨_, rfl⟩ | ⟨room, _⟩)
      · rfl
      · omega
  · have room : (pathIpLen self).val + 20 + (pathOptions self).val < r.val := by omega
    have notLe : ¬ core.convert.num.FromU64U32.from r ≤ full := by scalar_tac
    rw [ite_eq_right notLe, writeTail_effect self r result room]
    constructor
    · intro h; exact Or.inr ⟨room, h⟩
    · rintro (⟨no, _⟩ | ⟨_, h⟩)
      · omega
      · exact h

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
  rw [path_mtu_body]
  unfold pathBody
  simp only [network_read, ip_eq, stamps_read, bind_ok, uncurry_apply_pair, kept_self, lift,
    headers_eq, fullRun]
  have tail := tail_effect self
  have notV6 : pathV6 self = false → ¬ pathV6 self = true := fun v4 h => by rw [v4] at h; cases h
  have headers40 : pathV6 self = false → pathHeaders self = 40#u64 := fun v4 => by
    simp only [pathHeaders, v4]; rfl
  constructor
  · intro h
    cases v6 : pathV6 self
    · rw [ite_eq_right (notV6 v6)] at h
      by_cases zero : mtu = 0#u32
      · rw [ite_eq_left zero] at h
        by_cases noTotal : total = 0#u16
        · rw [ite_eq_left noTotal] at h
          rw [← Result.ok_injective h]
          exact .unreported (.unquoted v6 zero noTotal)
        · rw [ite_eq_right noTotal] at h
          obtain ⟨cur, current, h⟩ := ReceiveBufferProofs.bind_ok_inv h
          rw [headers40 v6, corrected_eq, bind_ok] at h
          obtain ⟨r, plateau, h⟩ := ReceiveBufferProofs.bind_ok_inv h
          have reported : PathReported self mtu total ihl (some r) :=
            .plateau v6 zero noTotal current plateau
          by_cases below : r < pathFloor self
          · rw [ite_eq_left below] at h
            rw [← Result.ok_injective h]
            exact .belowFloor reported below
          · rw [ite_eq_right below, tail r full fullVal] at h
            rcases h with ⟨noRoom, rfl⟩ | ⟨room, rawMss, mss, c, rawVal, mssVal, window, rfl⟩
            · exact .noRoom reported below noRoom
            · exact .written reported below room rawVal mssVal window
      · rw [ite_eq_right zero] at h
        have reported : PathReported self mtu total ihl (some mtu) := .given (Or.inr zero)
        by_cases below : mtu < pathFloor self
        · rw [ite_eq_left below] at h
          rw [← Result.ok_injective h]
          exact .belowFloor reported below
        · rw [ite_eq_right below, tail mtu full fullVal] at h
          rcases h with ⟨noRoom, rfl⟩ | ⟨room, rawMss, mss, c, rawVal, mssVal, window, rfl⟩
          · exact .noRoom reported below noRoom
          · exact .written reported below room rawVal mssVal window
    · rw [ite_eq_left v6] at h
      have reported : PathReported self mtu total ihl (some mtu) := .given (Or.inl v6)
      by_cases below : mtu < pathFloor self
      · rw [ite_eq_left below] at h
        rw [← Result.ok_injective h]
        exact .belowFloor reported below
      · rw [ite_eq_right below, ite_eq_right below, tail mtu full fullVal] at h
        rcases h with ⟨noRoom, rfl⟩ | ⟨room, rawMss, mss, c, rawVal, mssVal, window, rfl⟩
        · exact .noRoom reported below noRoom
        · exact .written reported below room rawVal mssVal window
  · intro run
    have roomVal (r : U32) : (core.convert.num.FromU64U32.from r).val = r.val :=
      core.convert.num.FromU64U32.from_val_eq r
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
          headers40 v4, corrected_eq, bind_ok, plateau, bind_ok, ite_eq_left below]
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
          headers40 v4, corrected_eq, bind_ok, plateau, bind_ok, ite_eq_right atFloor, ite_eq_left le]
    | written reported atFloor room rawVal mssVal window =>
      rename_i r rawMss mss c
      have finish := (tail r full fullVal _).mpr (Or.inr ⟨room, rawMss, mss, c, rawVal, mssVal, window, rfl⟩)
      cases reported with
      | given direct =>
        by_cases v6 : pathV6 self = true
        · rw [ite_eq_left v6, ite_eq_right atFloor, ite_eq_right atFloor]
          exact finish
        · have nonzero : mtu ≠ 0#u32 := direct.resolve_left v6
          rw [ite_eq_right v6, ite_eq_right nonzero, ite_eq_right atFloor]
          exact finish
      | plateau v4 zero quoted currentMss plateau =>
        rw [ite_eq_right (notV6 v4), ite_eq_left zero, ite_eq_right quoted, currentMss, bind_ok,
          headers40 v4, corrected_eq, bind_ok, plateau, bind_ok, ite_eq_right atFloor]
        exact finish

end TcpEffect
