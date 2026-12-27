import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import FictionetLayerTcp
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowCongestionHistory
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Seq.Constants

/-! # The path facts of a live row (`RowPathCong`)

A row invariant carried next to `RowMatchesInc` (in `TcpLayerTopRowsInvPlus`):
the native learned path MSS (`send_cold.path_mss`, the lowest raw MSS, path
MTU less the IP and TCP fixed headers, the row learned from ICMP; `FAR`
before any) against the log's path limit (MMS_S, `pathLimit`: what IP
supplies at OPEN, lowered by each validated reduction, RFC 1191, RFC 8201),
and the congestion SMSS against that path.

* `path_sync`: the two agree once both are cut to the opening value.
* `mss_path`: once a path is learned, SMSS plus the options every segment
  carries (the Timestamps option, RFC 7323 section 3.2) fits it.
* `path_floor`: the learned path MSS is at least 28. Native accepts no path
  MTU below the IPv4 minimum of 68 (RFC 791) or the IPv6 minimum of 1280
  (RFC 8200), so the raw MSS it learns is at least 28: above the largest
  option overhead of a segment without SYN (12 octets, `path_floor12`) and
  room for the options of a SYN (at most 20 octets).

These hold on every row with a four-tuple, TIME-WAIT included: no step in
TIME-WAIT moves the learned path, the send MSS or the log's path limit apart
(a size refusal there lowers them together), and a reopening row starts with
no learned path. `mss_path` and `cong_send` are about rows outside
TIME-WAIT; `cong_send_tw` keeps SMSS at the send MSS in TIME-WAIT too.

From these, the congestion clause of `RowMatchesInc` and the route facts of
`TcpLayerTopRouteFree`, SMSS is at most the spec's `smssCap`
(`RowPathCong.smss_le_smssCap`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopRowPath

/-- The IP version of a row's network. -/
def rowIpVersion {Bf Rn : Type} (row : conn.Conn Bf Rn) : IpVersion :=
  match row.ends.network with
  | .V4 _ _ => .v4
  | .V6 _ _ => .v6

/-- The option octets every non-RST segment of the row carries. -/
def rowOptions {Bf Rn : Type} (row : conn.Conn Bf Rn) : Nat :=
  match row.agreed.stamps with
  | .On => 12
  | .Off => 0

/-- The MSS TCP offers on a device is what the device carries less the TCP
header (`tcpDeviceMms`, RFC 9293 section 3.7.1). -/
theorem deviceMss_val_mms {Bf Rn : Type} (row : conn.Conn Bf Rn) (mtu : Aeneas.Std.U32) :
    (TcpEffect.deviceMss row.ends.network mtu).val = tcpDeviceMms (rowIpVersion row) mtu.val - 20 := by
  rw [TcpEffect.deviceMss_val]
  unfold TcpEffect.deviceMssNat tcpDeviceMms rowIpVersion
  cases row.ends.network <;> split <;> simp <;> omega

/-- The opening MMS_S of the row's IP version on the device (RFC 9293 section
3.7.1, `tcpDeviceMms`) less the TCP header: at device MTU 0 the default
path, 1500 octets for IPv4 and 1280 for IPv6, less the IP and TCP headers. -/
def openingMss (deviceMtu : Aeneas.Std.U32) {Bf Rn : Type} (row : conn.Conn Bf Rn) : Nat :=
  tcpDeviceMms (rowIpVersion row) deviceMtu.val - 20

/-- The path limit of the TCP layer's configuration for IP version `v`
after `p`. -/
noncomputable def cfgPath (deviceMtu : Aeneas.Std.U32) (rb : Usize) (key : Std.Array U8 32#usize) (v : IpVersion) (p : List Event) : Nat :=
  pathLimit ((tcpLocalConfigOf rb deviceMtu key).pathVersion v) p

/-- The path facts of the live row `row` against its incarnation `inc`. -/
structure RowPathCong (deviceMtu : Aeneas.Std.U32) {Bf Rn : Type} (row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop where
  path_sync : HasFourTuple row.state →
    ∀ (rb : Usize) (key : Std.Array U8 32#usize),
      min row.send_cold.path_mss.val (cfgPath deviceMtu rb key (rowIpVersion row) [] - fixedHeaderLen) =
        cfgPath deviceMtu rb key (rowIpVersion row) inc.proto - fixedHeaderLen
  mss_path : HasFourTuple row.state → row.state ≠ .TimeWait → row.send_cold.path_mss ≠ seq.FAR →
    row.congestion.mss.val + rowOptions row ≤ row.send_cold.path_mss.val
  path_floor : HasFourTuple row.state → 27 < row.send_cold.path_mss.val
  /-- Once a path MSS is learned, the send MSS with its options fits it. -/
  send_path : HasFourTuple row.state → row.send_cold.path_mss ≠ seq.FAR →
    row.agreed.send_mss.val + rowOptions row ≤ row.send_cold.path_mss.val
  /-- In SYN-SENT the send MSS with its options fits the opening MMS_S. -/
  syn_sent_open : row.state = .SynSent → row.agreed.send_mss.val + rowOptions row ≤ openingMss deviceMtu row
  /-- On a live row the congestion SMSS is the send MSS (RFC 5681 section 2). -/
  cong_send : HasFourTuple row.state → row.state ≠ .TimeWait → row.congestion.mss = row.agreed.send_mss
  /-- In TIME-WAIT too the congestion SMSS is the send MSS: no step in TIME-WAIT
  moves them apart (a size refusal or path reduction there cuts both to the same
  value). -/
  cong_send_tw : row.state = .TimeWait → row.congestion.mss = row.agreed.send_mss

/-- On every row with a four-tuple, TIME-WAIT included, the congestion SMSS is
the send MSS. -/
theorem RowPathCong.cong_eq {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : RowPathCong deviceMtu row inc) (four : HasFourTuple row.state) :
    row.congestion.mss = row.agreed.send_mss := by
  by_cases tw : row.state = .TimeWait
  · exact h.cong_send_tw tw
  · exact h.cong_send four tw

/-- The learned path MSS is above the largest option overhead of a segment without SYN. -/
theorem RowPathCong.path_floor12 {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : RowPathCong deviceMtu row inc) (four : HasFourTuple row.state) :
    12 < row.send_cold.path_mss.val :=
  Nat.lt_trans (by decide) (h.path_floor four)

/-- The opening path limit: what the device carries (`tcpDeviceMms`), 1480 for
IPv4 and 1240 for IPv6 at device MTU 0. -/
theorem cfgPath_nil (rb : Usize) (key : Std.Array U8 32#usize) (v : IpVersion) :
    cfgPath deviceMtu rb key v [] = tcpDeviceMms v deviceMtu.val := by
  cases v
  · exact (tcpLocalConfigOf_path_limits rb deviceMtu key).1
  · exact (tcpLocalConfigOf_path_limits rb deviceMtu key).2

/-! ## The path limit across log entries -/

/-- Protocol events that are no path-MTU event keep the path limit. -/
theorem pathLimit_append_quiet (cfg : LocalConfig) (p es : List Event)
    (h : ∀ e ∈ es, ∀ t n, e ≠ .pathMtuReduced t n ∧ e ≠ .pathMtuConfirmed t n) :
    pathLimit cfg (p ++ es) = pathLimit cfg p := by
  unfold pathLimit
  rw [List.foldl_append]
  generalize List.foldl _ cfg.initialPathLimit p = v
  induction es generalizing v with
  | nil => rfl
  | cons e rest ih =>
    rw [List.foldl_cons]
    have he := h e List.mem_cons_self
    have hrest := ih (fun e' he' => h e' (List.mem_cons_of_mem _ he'))
    cases e with
    | pathMtuReduced t n => exact absurd rfl (he t n).1
    | pathMtuConfirmed t n => exact absurd rfl (he t n).2
    | _ => exact hrest v

/-- `pathLimit` stays at or above any bound `B` that the initial limit and
every path MTU event meet. -/
theorem pathLimit_ge_of (cfg : LocalConfig) (p : List Event) (B : Nat)
    (h0 : B ≤ cfg.initialPathLimit)
    (h : ∀ e ∈ p, ∀ t n, (e = .pathMtuReduced t n ∨ e = .pathMtuConfirmed t n) → B ≤ n) :
    B ≤ pathLimit cfg p := by
  unfold pathLimit
  suffices hs : ∀ (l : List Event) acc, B ≤ acc → (∀ e ∈ l, ∀ t n,
      (e = .pathMtuReduced t n ∨ e = .pathMtuConfirmed t n) → B ≤ n) →
      B ≤ l.foldl (fun limit e => match e with
        | .pathMtuReduced _ n => min limit n
        | .pathMtuConfirmed _ n => min cfg.initialPathLimit n
        | _ => limit) acc from hs p _ h0 h
  intro l
  induction l with
  | nil => intro acc hacc _; exact hacc
  | cons e r ih =>
    intro acc hacc hl
    simp only [List.foldl_cons]
    apply ih _ _ (fun e' he' => hl e' (List.mem_cons_of_mem _ he'))
    cases e with
    | pathMtuReduced t n => exact Nat.le_min.mpr ⟨hacc, hl _ (List.mem_cons_self ..) t n (.inl rfl)⟩
    | pathMtuConfirmed t n => exact Nat.le_min.mpr ⟨h0, hl _ (List.mem_cons_self ..) t n (.inr rfl)⟩
    | _ => exact hacc

/-- Endpoint entries that log no path-MTU event keep the path limit. -/
theorem pathLimit_proj_append_quiet {M : Type} (cfg : LocalConfig) (tr es : List (Entry M))
    (h : ∀ e ∈ es, ∀ t n, e ≠ .wire (.pathMtuReduced t n) ∧ e ≠ .wire (.pathMtuConfirmed t n)) :
    pathLimit cfg (proj (tr ++ es)) = pathLimit cfg (proj tr) := by
  unfold proj
  rw [List.filterMap_append]
  apply pathLimit_append_quiet
  intro e he t n
  obtain ⟨y, hy, hev⟩ := List.mem_filterMap.mp he
  have hy' := h y hy t n
  refine ⟨?_, ?_⟩ <;> rintro rfl <;> cases y with
  | wire ev =>
    simp only [Entry.event?, Option.some.injEq] at hev
    subst hev
    first | exact hy'.1 rfl | exact hy'.2 rfl
  | _ => simp only [Entry.event?] at hev; (try split at hev) <;> simp_all

/-- A validated reduction to `n` cuts the path limit to `n`. -/
theorem pathLimit_proj_append_reduced {M : Type} (cfg : LocalConfig) (tr pre post : List (Entry M))
    (t n : Nat)
    (hpre : ∀ e ∈ pre, ∀ t n, e ≠ .wire (.pathMtuReduced t n) ∧ e ≠ .wire (.pathMtuConfirmed t n))
    (hpost : ∀ e ∈ post, ∀ t n, e ≠ .wire (.pathMtuReduced t n) ∧ e ≠ .wire (.pathMtuConfirmed t n)) :
    pathLimit cfg (proj (tr ++ (pre ++ .wire (.pathMtuReduced t n) :: post))) =
      min (pathLimit cfg (proj tr)) n := by
  have split : tr ++ (pre ++ .wire (.pathMtuReduced t n) :: post) =
      ((tr ++ pre) ++ [.wire (.pathMtuReduced t n)]) ++ post := by simp
  rw [split, pathLimit_proj_append_quiet cfg _ _ hpost]
  unfold proj
  rw [List.filterMap_append]
  have one : [Entry.wire (Message := M) (.pathMtuReduced t n)].filterMap Entry.event? =
      [Event.pathMtuReduced t n] := rfl
  rw [one]
  unfold pathLimit
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
  have := pathLimit_proj_append_quiet cfg tr pre hpre
  unfold pathLimit proj at this
  rw [this]

/-! ## Keeping the record -/

/-- A step that keeps the state leaves a row in TIME-WAIT only from TIME-WAIT. -/
theorem RowPathCong.tw_same {s s' : conn.State} (h : s' = s) : s' = .TimeWait → HasFourTuple s :=
  fun tw => by rw [← h, tw]; trivial

/-- The four-tuple before a step: outside TIME-WAIT from `st`, in it from `tw`. -/
theorem RowPathCong.four_before {s s' : conn.State}
    (st : HasFourTuple s' → s' ≠ .TimeWait → HasFourTuple s ∧ s ≠ .TimeWait)
    (tw : s' = .TimeWait → HasFourTuple s) (four : HasFourTuple s') : HasFourTuple s :=
  by by_cases h : s' = .TimeWait <;> [exact tw h; exact (st four h).1]

/-- A row that keeps the path state, SMSS and option use, against a log whose
path limit is unchanged, keeps the path facts. -/
theorem RowPathCong.of_same {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (h : RowPathCong deviceMtu row inc)
    (st : HasFourTuple row'.state → row'.state ≠ .TimeWait →
      HasFourTuple row.state ∧ row.state ≠ .TimeWait)
    (en : row'.ends.network = row.ends.network)
    (pm : row'.send_cold.path_mss = row.send_cold.path_mss)
    (cm : row'.congestion.mss = row.congestion.mss) (ag : row'.agreed.stamps = row.agreed.stamps)
    (pl : ∀ cfg, pathLimit cfg inc'.proto = pathLimit cfg inc.proto)
    (sm : row'.agreed.send_mss = row.agreed.send_mss := by first | rfl | assumption)
    (ss : row'.state = .SynSent → row.state = .SynSent := by first | exact id | assumption)
    (tw : row'.state = .TimeWait → HasFourTuple row.state := by
      first
        | exact TcpLayerTopRowPath.RowPathCong.tw_same rfl
        | exact fun _ => by assumption
        | exact TcpLayerTopRowPath.RowPathCong.tw_same (by assumption)
        | exact TcpLayerTopRowPath.RowPathCong.tw_same (Eq.symm (by assumption))) :
    RowPathCong deviceMtu row' inc' where
  path_sync := fun four rb key => by
    have hv : rowIpVersion row' = rowIpVersion row := by unfold rowIpVersion; rw [en]
    unfold cfgPath
    rw [pm, hv, pl]
    exact h.path_sync (RowPathCong.four_before st tw four) rb key
  mss_path := fun four live learned => by
    unfold rowOptions
    rw [pm, cm, ag]
    exact h.mss_path (st four live).1 (st four live).2 (pm ▸ learned)
  path_floor := fun four => by
    rw [pm]
    exact h.path_floor (RowPathCong.four_before st tw four)
  send_path := fun four learned => by
    unfold rowOptions
    rw [pm, sm, ag]
    exact h.send_path (RowPathCong.four_before st tw four) (pm ▸ learned)
  syn_sent_open := fun syn => by
    unfold rowOptions openingMss rowIpVersion
    rw [sm, ag, en]
    exact h.syn_sent_open (ss syn)
  cong_send := fun four live => by
    rw [cm, sm]
    exact h.cong_send (st four live).1 (st four live).2
  cong_send_tw := fun waiting => by
    rw [cm, sm]
    exact h.cong_eq (tw waiting)

/-- A step that keeps the state. -/
theorem RowPathCong.same_state {Bf Rn : Type} {row row' : conn.Conn Bf Rn}
    (st : row'.state = row.state) :
    HasFourTuple row'.state → row'.state ≠ .TimeWait → HasFourTuple row.state ∧ row.state ≠ .TimeWait :=
  fun four live => ⟨st ▸ four, st ▸ live⟩

/-- The path facts across entries that log no path-MTU event. -/
theorem RowPathCong.of_append {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {es : List (Entry Msg)} (h : RowPathCong deviceMtu row inc)
    (st : HasFourTuple row'.state → row'.state ≠ .TimeWait →
      HasFourTuple row.state ∧ row.state ≠ .TimeWait)
    (en : row'.ends.network = row.ends.network)
    (pm : row'.send_cold.path_mss = row.send_cold.path_mss)
    (cm : row'.congestion.mss = row.congestion.mss) (ag : row'.agreed.stamps = row.agreed.stamps)
    (hent : entries inc'.log = entries inc.log ++ es)
    (hq : ∀ e ∈ es, ∀ t n, e ≠ .wire (.pathMtuReduced t n) ∧ e ≠ .wire (.pathMtuConfirmed t n))
    (sm : row'.agreed.send_mss = row.agreed.send_mss := by first | rfl | assumption)
    (ss : row'.state = .SynSent → row.state = .SynSent := by first | exact id | assumption)
    (tw : row'.state = .TimeWait → HasFourTuple row.state := by
      first
        | exact TcpLayerTopRowPath.RowPathCong.tw_same rfl
        | exact fun _ => by assumption
        | exact TcpLayerTopRowPath.RowPathCong.tw_same (by assumption)
        | exact TcpLayerTopRowPath.RowPathCong.tw_same (Eq.symm (by assumption))) :
    RowPathCong deviceMtu row' inc' :=
  h.of_same st en pm cm ag (fun cfg => by
    show pathLimit cfg (proj (entries inc'.log)) = pathLimit cfg (proj (entries inc.log))
    rw [hent]
    exact pathLimit_proj_append_quiet cfg _ _ hq) sm ss tw

/-- The same row against an incarnation whose path limit for the row's IP
version reads the same. -/
theorem RowPathCong.of_cfgPath {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (h : RowPathCong deviceMtu row inc)
    (pl : ∀ (rb : Usize) (key : Std.Array U8 32#usize),
      cfgPath deviceMtu rb key (rowIpVersion row) inc'.proto = cfgPath deviceMtu rb key (rowIpVersion row) inc.proto) :
    RowPathCong deviceMtu row inc' where
  path_sync := fun four rb key => by rw [pl rb key]; exact h.path_sync four rb key
  mss_path := h.mss_path
  path_floor := h.path_floor
  send_path := h.send_path
  syn_sent_open := h.syn_sent_open
  cong_send := h.cong_send
  cong_send_tw := h.cong_send_tw

/-- A row without a four-tuple has no path facts to keep. -/
theorem RowPathCong.of_idle {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : ¬ HasFourTuple row.state) : RowPathCong deviceMtu row inc where
  path_sync := fun four => (h four).elim
  mss_path := fun four => (h four).elim
  path_floor := fun four => (h four).elim
  send_path := fun four => (h four).elim
  syn_sent_open := fun syn => (h (by rw [syn]; trivial)).elim
  cong_send := fun four => (h four).elim
  cong_send_tw := fun tw => (h (by rw [tw]; trivial)).elim

/-- A row that has learned no path, against a log with no path event: every
new connection (`start_sending` sets `path_mss := FAR`). -/
theorem RowPathCong.fresh {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (far : row.send_cold.path_mss = seq.FAR)
    (pl : ∀ cfg, pathLimit cfg inc.proto = pathLimit cfg [])
    (opening : row.state = .SynSent → row.agreed.send_mss.val + rowOptions row ≤ openingMss deviceMtu row)
    (csend : HasFourTuple row.state → row.state ≠ .TimeWait → row.congestion.mss = row.agreed.send_mss)
    (csendTw : row.state = .TimeWait → row.congestion.mss = row.agreed.send_mss) :
    RowPathCong deviceMtu row inc where
  path_sync := fun _ rb key => by
    have hnil := cfgPath_nil (deviceMtu := deviceMtu) rb key (rowIpVersion row)
    have heq : cfgPath deviceMtu rb key (rowIpVersion row) inc.proto = cfgPath deviceMtu rb key (rowIpVersion row) [] := by
      unfold cfgPath; exact pl _
    rw [heq, far, seq.FAR_val]
    rw [hnil]
    have := tcpDeviceMms_le (rowIpVersion row) deviceMtu.val
    simp only [fixedHeaderLen]
    omega
  mss_path := fun _ _ learned => (learned far).elim
  path_floor := fun _ => by rw [far, seq.FAR_val]; decide
  send_path := fun _ learned => (learned far).elim
  syn_sent_open := opening
  cong_send := csend
  cong_send_tw := csendTw

/-- A step that keeps the learned path and the path limit and sets SMSS and
the option use anew, with SMSS plus options fitting any learned path. -/
theorem RowPathCong.of_mss {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (h : RowPathCong deviceMtu row inc)
    (st : HasFourTuple row'.state → row'.state ≠ .TimeWait →
      HasFourTuple row.state ∧ row.state ≠ .TimeWait)
    (en : row'.ends.network = row.ends.network)
    (pm : row'.send_cold.path_mss = row.send_cold.path_mss)
    (fits : HasFourTuple row'.state → row'.state ≠ .TimeWait → row'.send_cold.path_mss ≠ seq.FAR →
      row'.congestion.mss.val + rowOptions row' ≤ row'.send_cold.path_mss.val)
    (pl : ∀ cfg, pathLimit cfg inc'.proto = pathLimit cfg inc.proto)
    (sfits : HasFourTuple row'.state → row'.send_cold.path_mss ≠ seq.FAR →
      row'.agreed.send_mss.val + rowOptions row' ≤ row'.send_cold.path_mss.val)
    (opening : row'.state = .SynSent → row'.agreed.send_mss.val + rowOptions row' ≤ openingMss deviceMtu row')
    (csend : HasFourTuple row'.state → row'.state ≠ .TimeWait → row'.congestion.mss = row'.agreed.send_mss)
    (csendTw : row'.state = .TimeWait → row'.congestion.mss = row'.agreed.send_mss)
    (tw : row'.state = .TimeWait → HasFourTuple row.state := by
      first
        | exact TcpLayerTopRowPath.RowPathCong.tw_same rfl
        | exact fun _ => by assumption
        | exact TcpLayerTopRowPath.RowPathCong.tw_same (by assumption)
        | exact TcpLayerTopRowPath.RowPathCong.tw_same (Eq.symm (by assumption))) :
    RowPathCong deviceMtu row' inc' where
  path_sync := fun four rb key => by
    have hv : rowIpVersion row' = rowIpVersion row := by unfold rowIpVersion; rw [en]
    unfold cfgPath
    rw [pm, hv, pl]
    exact h.path_sync (RowPathCong.four_before st tw four) rb key
  mss_path := fits
  path_floor := fun four => by
    rw [pm]
    exact h.path_floor (RowPathCong.four_before st tw four)
  send_path := sfits
  syn_sent_open := opening
  cong_send := csend
  cong_send_tw := csendTw

/-- SMSS set to a send MSS cut by the learned path, less at least the
row's option octets and at most 12 (`send_mss_for`), fits that path given the
floor. -/
theorem fits_of_cut (x p o opts cmss : Nat) (hcm : cmss = min x p - o) (ho : opts ≤ o)
    (h12 : o ≤ 12) (floor : 12 < p) : cmss + opts ≤ p := by
  omega

/-- A row whose learned path is cut to `min path_mss r` and whose SMSS is cut
to `min cmss (r - options)` (native `path_mtu`), against a log whose path
limit is cut to `min limit (r + 20)` for the row's IP version (a validated
reduction to `r + 20`, or no event when `r + 20` is at or above the limit),
keeps the path facts, given the floor survives (`path_mtu_preserves_floor`). -/
theorem RowPathCong.of_cut {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (h : RowPathCong deviceMtu row inc) (r : Nat) (hr : r < 2 ^ 32)
    (st : HasFourTuple row'.state → row'.state ≠ .TimeWait →
      HasFourTuple row.state ∧ row.state ≠ .TimeWait)
    (en : row'.ends.network = row.ends.network)
    (ag : row'.agreed.stamps = row.agreed.stamps)
    (pm : row'.send_cold.path_mss.val = min row.send_cold.path_mss.val r)
    (cm : row'.congestion.mss.val = min row.congestion.mss.val (r - rowOptions row))
    (sm : row'.agreed.send_mss.val = min row.agreed.send_mss.val (r - rowOptions row))
    (floor : HasFourTuple row'.state → 27 < row'.send_cold.path_mss.val)
    (pl : ∀ (rb : Usize) (key : Std.Array U8 32#usize),
      cfgPath deviceMtu rb key (rowIpVersion row) inc'.proto =
        min (cfgPath deviceMtu rb key (rowIpVersion row) inc.proto) (r + fixedHeaderLen))
    (ss : row'.state = .SynSent → row.state = .SynSent := by first | exact id | assumption)
    (tw : row'.state = .TimeWait → HasFourTuple row.state := by
      first
        | exact TcpLayerTopRowPath.RowPathCong.tw_same rfl
        | exact fun _ => by assumption
        | exact TcpLayerTopRowPath.RowPathCong.tw_same (by assumption)
        | exact TcpLayerTopRowPath.RowPathCong.tw_same (Eq.symm (by assumption))) :
    RowPathCong deviceMtu row' inc' where
  path_sync := fun four rb key => by
    have hv : rowIpVersion row' = rowIpVersion row := by unfold rowIpVersion; rw [en]
    have old := h.path_sync (RowPathCong.four_before st tw four) rb key
    rw [hv, pm, pl rb key]
    unfold fixedHeaderLen at old ⊢
    omega
  mss_path := fun four live _ => by
    have fl := floor four
    have hopt : rowOptions row' = rowOptions row := by unfold rowOptions; rw [ag]
    rw [hopt, cm, pm]
    have hle : rowOptions row ≤ 12 := by unfold rowOptions; split <;> decide
    by_cases far : row.send_cold.path_mss = seq.FAR
    · have hr : min row.send_cold.path_mss.val r = r := by
        rw [far, seq.FAR_val]
        omega
      rw [pm, hr] at fl
      rw [hr]
      omega
    · have old := h.mss_path (st four live).1 (st four live).2 far
      rw [pm] at fl
      omega
  path_floor := floor
  send_path := fun four _ => by
    have fl := floor four
    have hopt : rowOptions row' = rowOptions row := by unfold rowOptions; rw [ag]
    rw [hopt, sm, pm]
    have hle : rowOptions row ≤ 12 := by unfold rowOptions; split <;> decide
    by_cases far : row.send_cold.path_mss = seq.FAR
    · have hr : min row.send_cold.path_mss.val r = r := by
        rw [far, seq.FAR_val]
        omega
      rw [pm, hr] at fl
      rw [hr]
      omega
    · have old := h.send_path (RowPathCong.four_before st tw four) far
      rw [pm] at fl
      omega
  syn_sent_open := fun syn => by
    have old := h.syn_sent_open (ss syn)
    have hopt : rowOptions row' = rowOptions row := by unfold rowOptions; rw [ag]
    have hop : openingMss deviceMtu row' = openingMss deviceMtu row := by unfold openingMss rowIpVersion; rw [en]
    rw [hopt, hop, sm]
    omega
  cong_send := fun four live => by
    have old := h.cong_send (st four live).1 (st four live).2
    apply UScalar.eq_of_val_eq
    rw [cm, sm, old]
  cong_send_tw := fun waiting => by
    have old := h.cong_eq (tw waiting)
    apply UScalar.eq_of_val_eq
    rw [cm, sm, old]

/-- The crossing-SYN Timestamps step (`settle_crossing_stamps`): Timestamps
turn on and SMSS loses the option's 12 octets, the learned path and the log's
path limit stay. -/
theorem RowPathCong.of_stamps_on {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (h : RowPathCong deviceMtu row inc)
    (st : HasFourTuple row'.state → row'.state ≠ .TimeWait →
      HasFourTuple row.state ∧ row.state ≠ .TimeWait)
    (en : row'.ends.network = row.ends.network)
    (pm : row'.send_cold.path_mss = row.send_cold.path_mss)
    (on : row'.agreed.stamps = .On)
    (cm : row'.congestion.mss.val = row.congestion.mss.val - 12)
    (sm : row'.agreed.send_mss.val = row.agreed.send_mss.val - 12)
    (pl : ∀ cfg, pathLimit cfg inc'.proto = pathLimit cfg inc.proto)
    (opening : row'.state = .SynSent → row'.agreed.send_mss.val + rowOptions row' ≤ openingMss deviceMtu row')
    (tw : row'.state = .TimeWait → HasFourTuple row.state := by
      first
        | exact TcpLayerTopRowPath.RowPathCong.tw_same rfl
        | exact fun _ => by assumption
        | exact TcpLayerTopRowPath.RowPathCong.tw_same (by assumption)
        | exact TcpLayerTopRowPath.RowPathCong.tw_same (Eq.symm (by assumption))) :
    RowPathCong deviceMtu row' inc' :=
  h.of_mss st en pm (fun four live learned => by
    have old := h.mss_path (st four live).1 (st four live).2 (pm ▸ learned)
    have fl := h.path_floor (st four live).1
    have hopt : rowOptions row' = 12 := by unfold rowOptions; rw [on]
    rw [hopt, cm, pm]
    omega) pl (fun four learned => by
    have old := h.send_path (RowPathCong.four_before st tw four) (pm ▸ learned)
    have fl := h.path_floor (RowPathCong.four_before st tw four)
    have hopt : rowOptions row' = 12 := by unfold rowOptions; rw [on]
    rw [hopt, sm, pm]
    omega) opening (fun four live => by
    have old := h.cong_send (st four live).1 (st four live).2
    apply UScalar.eq_of_val_eq
    rw [cm, sm, old]) (fun waiting => by
    have old := h.cong_eq (tw waiting)
    apply UScalar.eq_of_val_eq
    rw [cm, sm, old]) tw

/-! ## SMSS against the spec's cap -/

/-- The arithmetic of `smss_le_smssCap`. -/
theorem cap_arith (cm p sm L L0 lim o ts : Nat) (path : p = 2 ^ 64 - 1 ∨ cm + o ≤ p)
    (hcap : cm ≤ min sm lim - o) (hlim : lim = L0 - 20) (hsync : min p (L0 - 20) = L - 20)
    (hts : ts ≤ o) (hfl : 12 < p) (hL0 : L0 ≤ 65535) : cm ≤ min (sm + 20) L - (20 + ts + 0) := by
  subst hlim
  simp only [Nat.min_def] at hcap hsync ⊢
  rcases path with path | path <;> split_ifs at hcap hsync ⊢ <;> omega

/-- SMSS is at most `smssCap` (RFC 5681 section 2: SMSS "is the size of the
largest segment that the sender can transmit"), for an established row
outside SYN-SENT and TIME-WAIT whose log has no source route: SendMSS and the
opening MMS_S bound it by the congestion clause, the learned path by
`mss_path`, and the log's path limit is the opening one cut by the learned path
(`path_sync`); the Timestamps option counts against the cap only when it is
in use, which the agreement clause ties to the row's option use. -/
theorem RowPathCong.smss_le_smssCap_of_cap {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (rmi : RowMatchesInc deviceMtu lwB lwE l nm row inc) (hp : RowPathCong deviceMtu row inc)
    (hroute : returnRoutes (entries inc.log) = [] ∧ userRoute (entries inc.log) = none)
    (four : HasFourTuple row.state) (live : row.state ≠ .TimeWait) (hss : row.state ≠ .SynSent)
    (hpeer : (peerSyn (proj (entries inc.log))).isSome = true)
    (hcap' : row.congestion.mss.val ≤
      min inc.agreed.sendMss (TcpEffect.deviceMss row.ends.network deviceMtu).val -
        rowOptions row)
    (rb : Usize) (key : Std.Array U8 32#usize) (net : Network) (hnet : network inc.pair = some net) :
    row.congestion.mss.val ≤ smssCap (tcpLocalConfigOf rb deviceMtu key) net inc.agreed (entries inc.log) := by
  have hts : inc.agreed.tsOk = (match row.agreed.stamps with | .On => true | .Off => false) :=
    (rmi.agreed_sync four hss).2.2.2.1
  have hpair := rmi.pair_eq four
  have hsync := hp.path_sync four rb key
  have hfloor := hp.path_floor12 four
  have hmp := hp.mss_path four live
  have hsend : sendMssNow net.version inc.agreed (proj (entries inc.log)) = inc.agreed.sendMss := by
    unfold sendMssNow; simp [hpeer]
  have hroute0 : routeOptionFloor net (entries inc.log) = 0 := by
    simp [routeOptionFloor, hroute.1, hroute.2]
  have hver : net.version = rowIpVersion row := by
    rw [← hpair] at hnet
    unfold rowIpVersion
    unfold endsToPair at hnet
    cases hn : row.ends.network <;> simp only [hn, network, Option.some.injEq] at hnet <;>
      subst hnet <;> rfl
  have htsle : (if tsOkNow inc.agreed (proj (entries inc.log)) then 12 else 0) ≤ rowOptions row := by
    unfold rowOptions
    by_cases hon : row.agreed.stamps = .On
    · simp only [hon]; split <;> omega
    · have hoff : row.agreed.stamps = .Off := by
        cases hh : row.agreed.stamps
        · rfl
        · exact absurd hh hon
      simp only [hoff] at hts ⊢
      have : tsOkNow inc.agreed (proj (entries inc.log)) = false := by
        unfold tsOkNow; rw [hts]; simp only [Bool.and_false, Bool.false_and]
      simp [this]
  unfold smssCap effSndMss
  rw [hsend, hroute0, hver]
  have hnil := cfgPath_nil (deviceMtu := deviceMtu) rb key (rowIpVersion row)
  unfold cfgPath at hsync hnil
  have hproto : inc.proto = proj (entries inc.log) := rfl
  rw [hproto] at hsync
  generalize (if tsOkNow inc.agreed (proj (entries inc.log)) then 12 else 0) = ts at htsle ⊢
  generalize pathLimit ((tcpLocalConfigOf rb deviceMtu key).pathVersion (rowIpVersion row))
    (proj (entries inc.log)) = L at hsync ⊢
  generalize hL0 : pathLimit ((tcpLocalConfigOf rb deviceMtu key).pathVersion (rowIpVersion row)) [] = L0 at hsync hnil
  unfold fixedHeaderLen at hsync ⊢
  generalize rowOptions row = o at hcap' hmp htsle
  have hlim : (TcpEffect.deviceMss row.ends.network deviceMtu).val = L0 - 20 := by
    rw [deviceMss_val_mms, ← hnil]
  have hL0le : L0 ≤ 65535 := by
    rw [hnil]; exact tcpDeviceMms_le _ _
  have path : row.send_cold.path_mss.val = 2 ^ 64 - 1 ∨
      row.congestion.mss.val + o ≤ row.send_cold.path_mss.val := by
    by_cases far : row.send_cold.path_mss = seq.FAR
    · left; rw [far, seq.FAR_val]; rfl
    · right; exact hmp far
  exact cap_arith _ _ _ _ L0 _ o ts path hcap' hlim hsync htsle hfloor hL0le

/-- `smss_le_smssCap_of_cap` for an established row, its cap read from the
congestion clause. -/
theorem RowPathCong.smss_le_smssCap {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (rmi : RowMatchesInc deviceMtu lwB lwE l nm row inc) (hp : RowPathCong deviceMtu row inc)
    (hroute : returnRoutes (entries inc.log) = [] ∧ userRoute (entries inc.log) = none)
    (four : HasFourTuple row.state) (live : row.state ≠ .TimeWait) (hss : row.state ≠ .SynSent)
    (hest : established inc.agreed inc.proto = true)
    (rb : Usize) (key : Std.Array U8 32#usize) (net : Network) (hnet : network inc.pair = some net) :
    row.congestion.mss.val ≤ smssCap (tcpLocalConfigOf rb deviceMtu key) net inc.agreed (entries inc.log) := by
  obtain ⟨-, -, hcap, -⟩ := rmi.cong_sync four hest
  have hpeer : (peerSyn (proj (entries inc.log))).isSome = true := by
    unfold established at hest
    exact (Bool.and_eq_true _ _ ▸ hest).1
  exact RowPathCong.smss_le_smssCap_of_cap rmi hp hroute four live hss hpeer hcap rb key net hnet

#print axioms RowPathCong.smss_le_smssCap_of_cap
#print axioms RowPathCong.of_same
#print axioms RowPathCong.of_append
#print axioms RowPathCong.of_idle
#print axioms RowPathCong.fresh
#print axioms RowPathCong.of_mss
#print axioms RowPathCong.of_cut
#print axioms RowPathCong.of_stamps_on
#print axioms pathLimit_proj_append_reduced
#print axioms RowPathCong.smss_le_smssCap

end TcpLayerTopRowPath
