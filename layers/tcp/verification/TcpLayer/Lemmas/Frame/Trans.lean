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
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowCongestionHistory
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.Reads.RowMatchesIncRowFrame
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopFrame

/-! # The frame theorem for `RowMatchesInc` (`TcpLayerTopFrame`)

## Each field across a log step

`Fld.log_frame`: a field holds for the same row against the record's log
after a step (`inc.appendOwn sfx`, call log `l'`) when it held before and
the step keeps every group of log observers the field reads
(`Fld.logReads`). Proved once per field.

Two fields need more than their own statement: `retrans_sync` reads the
retransmission observers at SND.UNA only while SND.UNA is outstanding, which
follows from `snd_sync` of the same match and the row's send bounds
(`RowBounds`, a conjunct of `RowsInv.slot_wf` for every row with a four-tuple:
`rowBounds_of_rowsInv`);
`rcv_sync` reads the ACKs sent against RCV.NXT, which its own receive-state
conjunct ties to the row.
-/

/-- The send bounds of a live row (`RowsInv.slot_wf`): ISS ≤ SND.UNA ≤ SND.MAX
and at most 2^30 + 2 octets in flight. -/
def RowBounds {Bf Rn : Type} (row : conn.Conn Bf Rn) : Prop :=
  row.send.iss.val ≤ row.send.una.val ∧ row.send.una.val ≤ row.send.max.val ∧
    row.send.max.val - row.send.una.val ≤ 1073741826

/-- SND.UNA is outstanding while SND.UNA < SND.MAX, within the window. -/
theorem outstanding_una_of (st : SndState) (u m : Nat)
    (hiss : st.iss.isSome = true) (huna : st.una = UInt32.ofNat u) (hnxt : st.nxt = UInt32.ofNat m)
    (hlt : u < m) (hdiff : m - u ≤ 1073741826) :
    outstanding st (UInt32.ofNat u) = true := by
  unfold outstanding
  rw [hiss, Bool.true_and, ← TcpProtoSpec.SerialEquivalence.inRange32_eq, huna, hnxt]
  have hzero : (UInt32.ofNat u - UInt32.ofNat u).toNat = 0 := by
    change ((UInt32.ofNat u).toBitVec - (UInt32.ofNat u).toBitVec).toNat = 0; simp
  have hsub : (UInt32.ofNat m - UInt32.ofNat u).toNat = m - u := by
    have hm : (UInt32.ofNat m).toNat = m % 4294967296 := by simp
    have hu : (UInt32.ofNat u).toNat = u % 4294967296 := by simp
    rw [UInt32.toNat_sub, hm, hu]
    have h1 : m % 4294967296 = (u + (m - u)) % 4294967296 := by congr 1; omega
    omega
  change decide ((UInt32.ofNat u - UInt32.ofNat u).toNat < (UInt32.ofNat m - UInt32.ofNat u).toNat) = true
  rw [hzero, hsub]; simp [hlt]

section
variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}

/-- The fields whose log reads go only through their groups of log observers:
all but `retrans_sync` (it also reads the row's send bounds) and `agreed_sync`
(it reads the Agreed itself). -/
def Fld.swapFrames : Fld → Bool
  | .retrans_sync | .agreed_sync | .syn_ack_ts_offer | .unacked_rx_le => false
  | _ => true

end

end TcpLayerTopFrame

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false
set_option linter.unusedSimpArgs false

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopFrame

/-! ## Keeping a group of log observers composes

`Obs.KeptTo.trans`: keeping a group composes over consecutive steps, each to a
log of its own; `Obs.Kept.trans` is its case for appended events.
A step that keeps group `o` from `l1`, `inc` to `l2`,
`inc.appendOwn s1`, followed by one that keeps it from there to `l3` and
`(inc.appendOwn s1).appendOwn s2`, keeps it from `l1`, `inc` to `l3`,
`inc.appendOwn (s1 ++ s2)`. So the events of a step are taken one at a time:
each event class proves which groups one event keeps, and a step of several
events keeps a group when each of its events does.
-/

/-- Keeping a group composes over consecutive steps, each to a log of its own. -/
theorem Obs.KeptTo.trans (o : Obs) {nm : Nat} {l1 l2 l3 : List (CallsEv Msg)}
    {inc1 inc2 inc3 : Inc Msg}
    (h1 : o.KeptTo deviceMtu nm l1 inc1 l2 inc2) (h2 : o.KeptTo deviceMtu nm l2 inc2 l3 inc3) :
    o.KeptTo deviceMtu nm l1 inc1 l3 inc3 := by
  cases o <;> simp only [Obs.KeptTo, keptOf] at h1 h2 ⊢
  case names => exact fun n hn => h2 n (h1 n hn)
  case live =>
    exact ⟨fun x => h2.1 (h1.1 x), fun x => h2.2.1 (h1.2.1 x), fun x => h2.2.2.1 (h1.2.2.1 x),
      fun x => h2.2.2.2.1 (h1.2.2.2.1 x), fun x => h2.2.2.2.2 (h1.2.2.2.2 x)⟩
  case obl => exact fun x => h2 (h1 x)
  case pathRoom => exact fun x => h2 (h1 x)
  case ackSince => exact fun x => h2 (h1 x)
  case listenLog => exact fun b port x => h2 b port (h1 b port x)
  case congF =>
    intro Bf Rn bR bM eR eM lwB lwE row x
    exact h2 Bf Rn bR bM eR eM lwB lwE row (h1 Bf Rn bR bM eR eM lwB lwE row x)
  case ecnF =>
    intro Bf Rn bR bM eR eM lwB lwE row x
    exact h2 Bf Rn bR bM eR eM lwB lwE row (h1 Bf Rn bR bM eR eM lwB lwE row x)
  case karnF =>
    intro Bf Rn bR bM eR eM lwB lwE row x
    exact h2 Bf Rn bR bM eR eM lwB lwE row (h1 Bf Rn bR bM eR eM lwB lwE row x)
  case pfx =>
    obtain ⟨a, ha⟩ := h1
    obtain ⟨b, hb⟩ := h2
    exact ⟨a ++ b, by rw [hb, ha, List.append_assoc]⟩
  case sentAcks =>
    refine ⟨h2.1.trans h1.1, fun n e hn hok => h2.2 n e ?_ (h1.2 n e hn hok)⟩
    obtain ⟨rs, hrs, hnx⟩ := hn
    exact ⟨rs, by rw [h1.1]; exact hrs, hnx⟩
  case ts =>
    refine ⟨fun x => h2.1 (h1.1 x), fun tc2 htc2 => ?_⟩
    obtain ⟨tc1, htc1, a1, a2, a3, a4⟩ := h2.2 tc2 htc2
    obtain ⟨tc, htc, b1, b2, b3, b4⟩ := h1.2 tc1 htc1
    exact ⟨tc, htc, a1.trans b1, a2.trans b2, a3.trans b3, a4.trans b4⟩
  case stall =>
    refine ⟨h2.1.trans h1.1, fun y hy => ?_⟩
    obtain ⟨a1, a2, a3⟩ := h1.2 y hy
    obtain ⟨b1, b2, b3⟩ := h2.2 y (by rw [h1.1]; exact hy)
    exact ⟨b1.trans a1, b2.trans a2, fun k hk => b3 k (a3 k hk)⟩
  case cubicCa => exact h1.trans h2
  case closures => exact fun x => h2 (h1 x)
  case probeLatch => exact h2.trans h1
  case newest => exact fun y x => h1 y (h2 y x)
  case invalidAckAt => exact fun rb k => (h2 rb k).trans (h1 rb k)
  all_goals first
    | exact h2.trans h1
    | simp only [h2, h1, and_self, implies_true]

/-- Keeping a group composes over consecutive events. -/
theorem Obs.Kept.trans (o : Obs) {nm : Nat} {l1 l2 l3 : List (CallsEv Msg)} {inc : Inc Msg}
    {s1 s2 : List (Ev Msg)}
    (h1 : o.Kept deviceMtu nm l1 inc l2 s1) (h2 : o.Kept deviceMtu nm l2 (Inc.appendOwn inc s1) l3 s2) :
    o.Kept deviceMtu nm l1 inc l3 (s1 ++ s2) := by
  have h := Obs.KeptTo.trans o (nm := nm) (l1 := l1) (l2 := l2) (l3 := l3) (inc1 := inc)
    (inc2 := Inc.appendOwn inc s1)
    (inc3 := Inc.appendOwn (Inc.appendOwn inc s1) s2) h1 h2
  rw [appendOwn_appendOwn] at h
  exact h

/-- Events that send no ACK-bearing segment without SYN or RST keep `ackSince`. -/
theorem Obs.ackSince_kept {nm : Nat} {l l' : List (CallsEv Msg)} {inc : Inc Msg}
    {sfx : List (Ev Msg)} (h : ∀ e ∈ entries sfx, AckSend e = false) :
    Obs.ackSince.Kept deviceMtu nm l inc l' sfx := by
  simp only [Obs.Kept, keptOf]
  intro hr
  rw [appendOwn_entries]
  exact readSinceAck_append h hr

end TcpLayerTopFrame

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false
set_option linter.unusedSimpArgs false

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false
set_option linter.unusedSimpArgs false

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopFrame

/-! ## The frame theorem

A step takes a row `row` matched against its record's last log `inc` and the
call log `l` to a row `row'`, the log `inc.appendOwn sfx` (its own events
with `sfx` appended) and a call log `l'`. It states:

* `changed`: the row parts it may change; every other part is kept
  (`Part.Same`: equal, or for `now` grown);
* `kept`: the groups of log observers its events keep (`Obs.Kept`).

`rowMatchesInc_frame` then gives the new match from the old one, the row's
send bounds, and a proof of only the touched fields: those that read a
changed part or a group not in `kept` (`Fld.Touched`). Every other field is
carried by `Fld.row_frame` and `Fld.log_frame`, each proved once per field.

Use: `refine rowMatchesInc_frame hm hb [parts] hparts [groups] hgroups ?_`,
then `frame_rest`, which leaves one goal per touched field, named by the
field (`case owed_sync => ...`).
-/

/-- Field `f` reads a part in `changed` or a group of log observers not in `kept`. -/
def Fld.Touched (f : Fld) (changed : List Part) (kept : List Obs) : Bool :=
  f.rowReads.any (fun p => decide (p ∈ changed)) || f.logReads.any (fun o => decide (o ∉ kept))

theorem Fld.untouched_row {f : Fld} {changed : List Part} {kept : List Obs}
    (h : f.Touched changed kept = false) : ∀ p ∈ f.rowReads, p ∉ changed := by
  intro p hp hc
  simp only [Fld.Touched, Bool.or_eq_false_iff, List.any_eq_false, decide_eq_true_eq] at h
  exact h.1 p hp hc

theorem Fld.untouched_log {f : Fld} {changed : List Part} {kept : List Obs}
    (h : f.Touched changed kept = false) : ∀ o ∈ f.logReads, o ∈ kept := by
  intro o ho
  simp only [Fld.Touched, Bool.or_eq_false_iff, List.any_eq_false, decide_eq_true_eq] at h
  exact Classical.byContradiction fun hn => h.2 o ho hn

section
variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}

/-- `ack_owed_read` on a log whose last protocol event is an arrival: an arrival whose reply the
pacing did not withhold leaves ACK credit (RFC 5681 section 4.2). -/
theorem ackOwedRead_of_received {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    {p : List Event} {x : Rx} (hp : inc.proto = p ++ [.received x])
    (answered : x.replyWithheld = false) :
    Fld.ack_owed_read.holds deviceMtu lwB lwE l nm row inc := by
  intro _ _ _ h0 _
  rw [hp] at h0
  have := ackAllowance_snoc_received_pos inc.agreed p x answered
  omega

/-- The row-only frame: a step that changes only the parts in `changed` and
leaves the logs as they were keeps every field that reads no changed part. -/
theorem rowMatchesInc_row_step {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row row' : conn.Conn Bf Rn} {inc : Inc Msg}
    (hm : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (changed : List Part) (hrow : ∀ p, p ∉ changed → p.Same row row')
    (hrest : ∀ f : Fld, f.rowReads.any (fun p => decide (p ∈ changed)) = true →
      f.holds deviceMtu lwB lwE l nm row' inc) :
    RowMatchesInc deviceMtu lwB lwE l nm row' inc := by
  refine rowMatchesInc_ofFields fun f => ?_
  cases ht : f.rowReads.any (fun p => decide (p ∈ changed)) with
  | true => exact hrest f ht
  | false =>
    have hrow' : RowAgree f.rowReads row row' := fun p hp => hrow p (by
      intro hc
      simp only [List.any_eq_false, decide_eq_true_eq] at ht
      exact ht p hp hc)
    exact f.row_frame hrow' (rowMatchesInc_field hm f)

end

/-- After `refine rowMatchesInc_frame ... ?_` (or `rowMatchesInc_row_step`):
one goal per touched field, the untouched ones closed by evaluation. -/
macro "frame_rest" : tactic =>
  `(tactic| (intro f hf; cases f <;> first | exact absurd hf (by decide) | clear hf))

end TcpLayerTopFrame

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false
set_option linter.unusedSimpArgs false

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false
set_option linter.unusedSimpArgs false

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopFrame

/-! ## A frame for steps that change the row's state and the Agreed

`rowMatchesInc_frame` carries the fields of
`RowMatchesInc` a step does not touch, for a step that keeps the record's
Agreed (`Inc.appendOwn`) and, through `Part.state`, keeps the row's state for
almost every field. A SYN-SENT SYN,ACK changes both: the state becomes
ESTABLISHED and the Agreed is swapped. This section widens the frame:

* `Fld.offIn f s`: field `f` says nothing while the row is in state `s`
  (every clause is guarded by another state). `Fld.off_holds`.
* `Fld.offAcked f`: field `f` says nothing once our SYN is acknowledged
  (ISS < SND.UNA <= SND.MAX). `Fld.offAcked_holds`.
* `Fld.stateBlind f` and `StateNeutral s`: `f` reads the state only through
  `HasFourTuple` and the TIME-WAIT, CLOSING, LAST-ACK, FIN-WAIT-2 and LISTEN
  tests, which agree on SYN-SENT, ESTABLISHED and CLOSE-WAIT.
  `Fld.state_frame` carries `f` across a state change inside `StateNeutral`
  that does not enter SYN-SENT from another state (`NotIntoSynSent`, for the
  guard of `ecn_sync`'s marker clause).
* `CrossingStates s s'`: SYN-SENT -> SYN-RECEIVED (a crossing `<SYN>`), across
  which the same tests agree. `Fld.state_frame_crossing`.
* `rowMatchesInc_step`: the generic producer. The log side is any log `inc'`
  of the same record start and pair (the Agreed may change): the step names
  the groups of log observers its events keep (`Obs.KeptTo`, from the kind of
  event), and any further fields whose log reads it keeps (`FieldKept`), and
  proves the fields `Fld.Needs` leaves, one goal per field (`step_rest`).
-/

/-- Every field, once. -/
def Fld.all : List Fld :=
  [.in_names, .not_ended, .not_awaiting_rst, .not_pending_abort, .no_abort_call, .no_owed_rst,
    .no_pending_obl, .sent_le_now, .pair_eq, .phase_eq, .listening_eq, .listen_sync,
    .syn_sent_syns, .syn_recv_passive, .syn_recv_reopened, .syn_recv_reopen_log,
    .syn_recv_not_resumed, .syn_recv_listen_carried, .agreed_scaling_sync, .agreed_sack_sync,
    .repair_sack_sync, .live_sync, .state_sync,
    .fin_called_iff,
    .fin_in_closing, .fin_sent_iff, .snd_sync, .edge_sync, .unsent_syn_no_syns, .rcv_sync,
    .rx_ack_window_sync, .rx_urgent_sync, .agreed_sync, .our_syns_ws, .ts_sync, .settings_sync,
    .cong_sync, .cubic_sync, .ecn_sync, .owed_sync, .receive_mss_ok, .device_mss_sync, .v6_device, .smss_le_send_mss, .path_room, .syn_unacked_no_text,
    .syn_ack_peer_sync, .ecn_setup_syn_ack, .urgent_sync, .alive_sync, .ack_allowance_sync, .ack_owed_read,
    .ack_timer_unacked, .syn_probe_unanswered, .tw_una_max, .tw_retransmit_clear,
    .settings_reads, .retrans_sync, .probe_at_sync, .rto_sync, .retrans_timer_ge_lastSend, .last_send_rto,
    .karn_sync, .sent_before, .written_eq, .send_buf_bytes, .recv_buf_bytes, .recv_early_bytes,
    .early_above_next, .kept_fin_backed, .rx_urgent_floor, .crossing_offers,
    .syn_recv_crossing_offer, .syn_unacked_fin_sent, .early_fin_below_edge,
    .syn_unacked_syn_acks, .syn_ack_ts_stamps, .syn_sent_edge, .syn_ack_ts_offer, .unacked_rx_le, .stream_closed,
    .early_last_newest, .orphan_release, .ka_owed_rxs_due, .invalid_ack_sync, .passive_binding_sync,
    .release_orphaned]

theorem Fld.mem_all (f : Fld) : f ∈ Fld.all := by
  cases f <;> simp [Fld.all]

/-- Field `f` says nothing while the row is in state `s`. -/
def Fld.offIn : Fld → conn.State → Bool
  | .orphan_release, s => match s with | .TimeWait => true | _ => false
  | .listen_sync, s => match s with | .Listen => false | _ => true
  | .syn_sent_syns, s | .syn_sent_edge, s => match s with | .SynSent => false | _ => true
  | .syn_recv_passive, s | .syn_recv_reopened, s | .syn_recv_reopen_log, s | .syn_recv_not_resumed, s
  | .syn_recv_listen_carried, s | .syn_recv_crossing_offer, s =>
    match s with | .SynReceived => false | _ => true
  | .fin_in_closing, s => match s with
    | .FinWait1 | .FinWait2 | .Closing | .LastAck | .TimeWait => false
    | _ => true
  | .syn_unacked_no_text, s => match s with | .FinWait1 => false | _ => true
  | .syn_unacked_fin_sent, s => match s with | .FinWait1 | .Closing => false | _ => true
  | .syn_ack_ts_stamps, s => match s with | .Closed | .Listen => true | _ => false
  | .syn_ack_peer_sync, s => match s with | .SynReceived | .FinWait1 => false | _ => true
  | .tw_una_max, s | .tw_retransmit_clear, s => match s with | .TimeWait => false | _ => true
  | .cubic_sync, s => match s with | .Closed | .Listen | .TimeWait => true | _ => false
  | .probe_at_sync, s => match s with | .Closed | .TimeWait => true | _ => false
  | _, _ => false

/-- Field `f` says nothing once our SYN is acknowledged. -/
def Fld.offAcked : Fld → Bool
  | .unsent_syn_no_syns | .syn_unacked_no_text | .syn_unacked_fin_sent | .syn_ack_peer_sync | .ecn_setup_syn_ack
  | .syn_probe_unanswered | .syn_unacked_syn_acks | .syn_ack_ts_offer => true
  | _ => false

/-- The states in which every state test of a `stateBlind` field agrees. -/
def StateNeutral : conn.State → Bool
  | .SynSent | .Established | .CloseWait => true
  | _ => false

/-- Field `f` reads the row's state only through `HasFourTuple`, `≠ TIME-WAIT`
and the LISTEN, TIME-WAIT, CLOSING, LAST-ACK and FIN-WAIT-2 tests. -/
def Fld.stateBlind : Fld → Bool
  | .pair_eq | .listening_eq | .state_sync | .fin_called_iff | .fin_sent_iff | .snd_sync | .edge_sync
  | .unsent_syn_no_syns | .rx_ack_window_sync | .cong_sync | .cubic_sync | .ecn_sync
  | .owed_sync | .repair_sack_sync
  | .receive_mss_ok | .device_mss_sync | .v6_device | .smss_le_send_mss | .urgent_sync | .retrans_sync | .probe_at_sync | .rto_sync
  | .retrans_timer_ge_lastSend | .last_send_rto | .karn_sync | .sent_before | .written_eq
  | .send_buf_bytes | .early_above_next | .kept_fin_backed | .ecn_setup_syn_ack
  | .syn_probe_unanswered | .early_last_newest | .orphan_release | .ka_owed_rxs_due | .invalid_ack_sync
  | .release_orphaned => true
  | _ => false

theorem hasFourTuple_eq_of_neutral {s s' : conn.State} (hn : StateNeutral s = true)
    (hn' : StateNeutral s' = true) : HasFourTuple s' = HasFourTuple s := by
  cases s <;> cases s' <;> simp_all [StateNeutral, HasFourTuple]

theorem timeWait_eq_of_neutral {s s' : conn.State} (hn : StateNeutral s = true)
    (hn' : StateNeutral s' = true) : (s' = .TimeWait) = (s = .TimeWait) := by
  cases s <;> cases s' <;> simp_all [StateNeutral]

/-- The change from `s` to `s'` does not enter SYN-SENT from another state. The
guard of `RowMatchesInc.ecn_sync`'s marker clause (`MarkerCovers`) reads
SYN-SENT; no step enters SYN-SENT from ESTABLISHED or CLOSE-WAIT. -/
def NotIntoSynSent : conn.State → conn.State → Bool
  | .SynSent, _ => true
  | _, .SynSent => false
  | _, _ => true

theorem synSent_of_notIntoSynSent {s s' : conn.State} (h : NotIntoSynSent s s' = true)
    (h' : s' = .SynSent) : s = .SynSent := by
  subst h'
  cases s <;> first | rfl | (simp [NotIntoSynSent] at h)

/-- The state changes outside `StateNeutral` across which every state test of a
`stateBlind` field agrees: SYN-SENT -> SYN-RECEIVED (a crossing `<SYN>`, RFC 9293
section 3.10.7.3). Both have a 4-tuple and fail the LISTEN, TIME-WAIT, CLOSING,
LAST-ACK and FIN-WAIT-2 tests. -/
def CrossingStates : conn.State → conn.State → Bool
  | .SynSent, .SynReceived => true
  | _, _ => false

theorem hasFourTuple_eq_of_crossing {s s' : conn.State} (hc : CrossingStates s s' = true) :
    HasFourTuple s' = HasFourTuple s := by
  cases s <;> cases s' <;> simp_all [CrossingStates, HasFourTuple]

theorem timeWait_eq_of_crossing {s s' : conn.State} (hc : CrossingStates s s' = true) :
    (s' = .TimeWait) = (s = .TimeWait) := by
  cases s <;> cases s' <;> simp_all [CrossingStates]

theorem synSent_of_crossing {s s' : conn.State} (hc : CrossingStates s s' = true) :
    s = .SynSent := by
  cases s <;> cases s' <;> first | rfl | (simp [CrossingStates] at hc)

section
variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}

/-- A field that says nothing in the row's state holds. -/
theorem Fld.off_holds (f : Fld) {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : f.offIn row.state = true) : f.holds deviceMtu lwB lwE l nm row inc := by
  cases f
  case cubic_sync =>
    cases state : row.state <;> rw [state] at h <;> simp [Fld.offIn] at h <;>
      simp [Fld.holds, rowCubicSync, state, HasFourTuple]
  case syn_ack_ts_stamps =>
    dsimp only [Fld.holds]
    intro hft
    cases hs : row.state <;> rw [hs] at h hft <;> simp [Fld.offIn] at h <;> simp [HasFourTuple] at hft
  case probe_at_sync =>
    dsimp only [Fld.holds, ProbeAtSync]
    intro hft hntw
    cases hs : row.state <;> rw [hs] at h hft hntw <;> simp [Fld.offIn] at h <;>
      simp [HasFourTuple] at hft hntw
  all_goals first
    | exact absurd h Bool.false_ne_true
    | (dsimp only [Fld.holds]
       cases hs : row.state <;> rw [hs] at h <;> simp [Fld.offIn] at h <;> simp [hs])

/-- A field that says nothing once our SYN is acknowledged holds. -/
theorem Fld.offAcked_holds (f : Fld) {lwB : PoolProofs.Lawful bR bM}
    {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : f.offAcked = true)
    (hack : row.send.iss.val < row.send.una.val ∧ row.send.una.val ≤ row.send.max.val) :
    f.holds deviceMtu lwB lwE l nm row inc := by
  have hne : row.send.una ≠ row.send.iss := fun e => by
    have := congrArg UScalar.val e; omega
  cases f
  all_goals try exact absurd h Bool.false_ne_true
  case unsent_syn_no_syns => intro _ hmx; omega
  case syn_unacked_no_text => intro _ he; exact absurd he hne
  case syn_unacked_fin_sent => intro _ he; exact absurd he hne
  case syn_unacked_syn_acks => intro _ he; exact absurd he hne
  case syn_ack_ts_offer => intro _ he; exact absurd he hne
  case syn_ack_peer_sync => intro _ _ he; exact absurd he hne
  case ecn_setup_syn_ack => intro _ _ he; exact absurd he hne
  case syn_probe_unanswered => intro _ he; exact absurd he hne

/-- The match of a row in one of the states `sts`, from a proof of only the fields not vacuous
in every state of `sts`: for a step that starts a new incarnation (a SYN taken in LISTEN or in
TIME-WAIT), where the old match carries nothing over. -/
theorem rowMatchesInc_of_states {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (sts : List conn.State) (hst : row.state ∈ sts)
    (h : ∀ f : Fld, sts.all f.offIn = false → f.holds deviceMtu lwB lwE l nm row inc) :
    RowMatchesInc deviceMtu lwB lwE l nm row inc := by
  refine rowMatchesInc_ofFields fun f => ?_
  cases hoff : sts.all f.offIn with
  | true => exact f.off_holds (List.all_eq_true.mp hoff _ hst)
  | false => exact h f hoff

section ProbeAt
variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}

/-- A move between states with a four-tuple and the same TIME-WAIT test keeps the field. -/
theorem probeAt_stateMove {row row' : conn.Conn Bf Rn} {a : TcpProtoSpec.Agreed} {q : List TcpProtoSpec.Event}
    (hft : HasFourTuple row'.state = HasFourTuple row.state)
    (htw : (row'.state = .TimeWait) = (row.state = .TimeWait)) (hl : row'.state ≠ .Listen)
    (hpre : row'.state = .SynSent ∨ row'.state = .SynReceived →
      row.state = .SynSent ∨ row.state = .SynReceived)
    (hs : ∀ p ∈ Fld.probe_at_sync.rowReads, p ≠ .state → p.Same row row')
    (h : ProbeAtSync row a q) :
    ProbeAtSync row' a q := by
  unfold ProbeAtSync at *
  have e2 : row'.send.una = row.send.una := hs .sendUna (by decide) (by decide)
  have e3 : row'.send.max = row.send.max := hs .sendMax (by decide) (by decide)
  have e4 : row'.retrans.probe_at = row.retrans.probe_at := hs .probeAt (by decide) (by decide)
  intro hft' hntw'
  have hf : HasFourTuple row.state := by rw [← hft]; exact hft'.resolve_right hl
  have hn : row.state ≠ .TimeWait := fun h0 => hntw' (htw ▸ h0)
  rw [e2, e3, e4]
  obtain ⟨hp1, hp2⟩ := h (Or.inl hf) hn
  refine ⟨?_, fun _ hlatch => hp2 hf hlatch⟩
  rcases hp1 with h0 | ⟨⟨-, s1, s2⟩, h1, h2⟩
  · exact Or.inl h0
  · refine Or.inr ⟨⟨hft'.resolve_right hl, fun e => ?_, fun e => ?_⟩, h1, h2⟩
    · rcases hpre (Or.inl e) with e' | e'
      · exact s1 e'
      · exact s2 e'
    · rcases hpre (Or.inr e) with e' | e'
      · exact s1 e'
      · exact s2 e'

end ProbeAt

/-- A state-blind field holds after a change of state inside `StateNeutral`, not
into SYN-SENT from another state, that keeps every other part it reads. -/
theorem Fld.state_frame (f : Fld) {lwB : PoolProofs.Lawful bR bM}
    {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row row' : conn.Conn Bf Rn} {inc : Inc Msg}
    (hb : f.stateBlind = true) (hn : StateNeutral row.state = true) (hn' : StateNeutral row'.state = true)
    (hns : NotIntoSynSent row.state row'.state = true)
    (hs : ∀ p ∈ f.rowReads, p ≠ .state → p.Same row row')
    (h : f.holds deviceMtu lwB lwE l nm row inc) : f.holds deviceMtu lwB lwE l nm row' inc := by
  have hft := hasFourTuple_eq_of_neutral hn hn'
  have htw := timeWait_eq_of_neutral hn hn'
  cases f
  all_goals try exact absurd hb Bool.false_ne_true
  case orphan_release =>
    exact orphanRelease_of_row_frame h (fun live => hft ▸ live) (fun wait => htw ▸ wait) hs
  case probe_at_sync =>
    exact probeAt_stateMove hft htw (by intro h0; rw [h0] at hn'; simp [StateNeutral] at hn')
      (fun e => by
        revert hns hn hn' e
        cases row.state <;> cases row'.state <;> simp [NotIntoSynSent, StateNeutral]) hs h
  case listening_eq =>
    dsimp only [Fld.holds] at h ⊢
    rw [h]
    cases hst : row.state <;> cases hst' : row'.state <;> simp_all [StateNeutral]
  case state_sync =>
    dsimp only [Fld.holds] at h ⊢
    intro hf'
    rw [hft] at hf'
    have e := h hf'
    cases hst : row.state <;> cases hst' : row'.state <;> simp_all [StateNeutral]
  case ecn_sync =>
    have efin : row'.send.fin = row.send.fin := hs .sendFin (by decide) (by decide)
    have emax : row'.send.max = row.send.max := hs .sendMax (by decide) (by decide)
    have eiss : row'.send.iss = row.send.iss := hs .sendIss (by decide) (by decide)
    have ede : TcpLayerTier1.eceDataEnd row'.send = TcpLayerTier1.eceDataEnd row.send :=
      TcpLayerTier1.eceDataEnd_congr efin emax
    -- The marker clause's guard: SYN-SENT after the change was SYN-SENT before it.
    have hG : (row.agreed.ecn = .On ∨ row'.state = .SynSent) →
        (row.agreed.ecn = .On ∨ row.state = .SynSent) :=
      fun g => g.imp id (synSent_of_notIntoSynSent hns)
    simp only [Fld.rowReads, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp,
      forall_eq, Part.Same, ne_eq, not_true_eq_false, false_implies, reduceCtorEq,
      not_false_eq_true, true_implies, true_and, and_true] at hs
    simp only [Fld.holds, ede, TcpLayerTier1.ecnReductionCeiling_congr eiss emax, hs, hft, htw, ne_eq] at h ⊢
    intro hf
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩ := h hf
    exact ⟨e1, e2, e3, fun g => e4 (hG g), e5, e6, e7, e8, e9, e10, fun g => e11 (hG g)⟩
  case cubic_sync =>
    exact cubicSync_of_same hft htw (hs .cubic (by decide) (by decide))
      (hs .ccAlgorithm (by decide) (by decide)) (hs .congestion (by decide) (by decide))
      (hs .sendIss (by decide) (by decide)) (hs .sendUna (by decide) (by decide)) h
  case ka_owed_rxs_due =>
    exact kaOwedRxsDue_of_row_frame h (fun live => hft ▸ live) hs
  all_goals
    simp only [Fld.rowReads, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp,
      forall_eq, Part.Same, ne_eq, not_true_eq_false, false_implies, reduceCtorEq,
      not_false_eq_true, true_implies, true_and, and_true] at hs
    simpa only [Fld.holds, rowCongestionHistory, rowPreviousLoss, rowAvoidanceHistory,
      rowRepairHistory, keptPeerFin, EarlyLastNewest, hs, textStart, hft, htw, ne_eq] using h

/-- A state-blind field holds after SYN-SENT -> SYN-RECEIVED (`CrossingStates`)
that keeps every other part it reads. -/
theorem Fld.state_frame_crossing (f : Fld) {lwB : PoolProofs.Lawful bR bM}
    {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row row' : conn.Conn Bf Rn} {inc : Inc Msg}
    (hb : f.stateBlind = true) (hc : CrossingStates row.state row'.state = true)
    (hs : ∀ p ∈ f.rowReads, p ≠ .state → p.Same row row')
    (h : f.holds deviceMtu lwB lwE l nm row inc) : f.holds deviceMtu lwB lwE l nm row' inc := by
  have hft := hasFourTuple_eq_of_crossing hc
  have htw := timeWait_eq_of_crossing hc
  cases f
  all_goals try exact absurd hb Bool.false_ne_true
  case orphan_release =>
    exact orphanRelease_of_row_frame h (fun live => hft ▸ live) (fun wait => htw ▸ wait) hs
  case probe_at_sync =>
    exact probeAt_stateMove hft htw (by intro h0; rw [h0] at hc; simp [CrossingStates] at hc)
      (fun _ => by revert hc; cases row.state <;> cases row'.state <;> simp [CrossingStates]) hs h
  case listening_eq =>
    dsimp only [Fld.holds] at h ⊢
    rw [h]
    cases hst : row.state <;> cases hst' : row'.state <;> simp_all [CrossingStates]
  case state_sync =>
    dsimp only [Fld.holds] at h ⊢
    intro hf'
    rw [hft] at hf'
    have e := h hf'
    cases hst : row.state <;> cases hst' : row'.state <;> simp_all [CrossingStates]
  case ecn_sync =>
    have efin : row'.send.fin = row.send.fin := hs .sendFin (by decide) (by decide)
    have emax : row'.send.max = row.send.max := hs .sendMax (by decide) (by decide)
    have eiss : row'.send.iss = row.send.iss := hs .sendIss (by decide) (by decide)
    have ede : TcpLayerTier1.eceDataEnd row'.send = TcpLayerTier1.eceDataEnd row.send :=
      TcpLayerTier1.eceDataEnd_congr efin emax
    -- The marker clause's guard held before the change: the row was in SYN-SENT.
    have hss : row.state = .SynSent := synSent_of_crossing hc
    simp only [Fld.rowReads, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp,
      forall_eq, Part.Same, ne_eq, not_true_eq_false, false_implies, reduceCtorEq,
      not_false_eq_true, true_implies, true_and, and_true] at hs
    simp only [Fld.holds, ede, TcpLayerTier1.ecnReductionCeiling_congr eiss emax, hs, hft, htw, ne_eq] at h ⊢
    intro hf
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩ := h hf
    exact ⟨e1, e2, e3, fun _ => e4 (Or.inr hss), e5, e6, e7, e8, e9, e10, fun _ => e11 (Or.inr hss)⟩
  case cubic_sync =>
    exact cubicSync_of_same hft htw (hs .cubic (by decide) (by decide))
      (hs .ccAlgorithm (by decide) (by decide)) (hs .congestion (by decide) (by decide))
      (hs .sendIss (by decide) (by decide)) (hs .sendUna (by decide) (by decide)) h
  case ka_owed_rxs_due =>
    exact kaOwedRxsDue_of_row_frame h (fun live => hft ▸ live) hs
  all_goals
    simp only [Fld.rowReads, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp,
      forall_eq, Part.Same, ne_eq, not_true_eq_false, false_implies, reduceCtorEq,
      not_false_eq_true, true_implies, true_and, and_true] at hs
    simpa only [Fld.holds, rowCongestionHistory, rowPreviousLoss, rowAvoidanceHistory,
      rowRepairHistory, keptPeerFin, EarlyLastNewest, hs, textStart, hft, htw, ne_eq] using h

/-- FIN-WAIT-1 to FIN-WAIT-2: an ACK covering our FIN (RFC 9293 section 3.10.7.4, FIN-WAIT-1
STATE). -/
def FinAckMove : conn.State → conn.State → Bool
  | .FinWait1, .FinWait2 => true
  | _, _ => false

theorem states_of_finAckMove {s s' : conn.State} (h : FinAckMove s s' = true) :
    s = .FinWait1 ∧ s' = .FinWait2 := by
  cases s <;> cases s' <;> simp_all [FinAckMove]

/-- Field `f` holds across FIN-WAIT-1 to FIN-WAIT-2 when every other part it reads is kept: a
`stateBlind` field other than `state_sync` (the only one whose FIN-WAIT-2 test it reads). -/
def Fld.finBlind (f : Fld) : Bool :=
  f.stateBlind && decide (f ≠ .state_sync)

theorem hasFourTuple_eq_of_finAck {s s' : conn.State} (hc : FinAckMove s s' = true) :
    HasFourTuple s' = HasFourTuple s := by
  cases s <;> cases s' <;> simp_all [FinAckMove, HasFourTuple]

theorem timeWait_eq_of_finAck {s s' : conn.State} (hc : FinAckMove s s' = true) :
    (s' = .TimeWait) = (s = .TimeWait) := by
  cases s <;> cases s' <;> simp_all [FinAckMove]

/-- A `finBlind` field holds after FIN-WAIT-1 to FIN-WAIT-2 (`FinAckMove`) that keeps every other
part it reads. -/
theorem Fld.state_frame_fin (f : Fld) {lwB : PoolProofs.Lawful bR bM}
    {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row row' : conn.Conn Bf Rn} {inc : Inc Msg}
    (hb : f.finBlind = true) (hc : FinAckMove row.state row'.state = true)
    (hs : ∀ p ∈ f.rowReads, p ≠ .state → p.Same row row')
    (h : f.holds deviceMtu lwB lwE l nm row inc) : f.holds deviceMtu lwB lwE l nm row' inc := by
  have hft := hasFourTuple_eq_of_finAck hc
  have htw := timeWait_eq_of_finAck hc
  obtain ⟨e1, e2⟩ := states_of_finAckMove hc
  cases f
  all_goals try exact absurd hb (by decide)
  case orphan_release =>
    exact orphanRelease_of_row_frame h (fun live => hft ▸ live) (fun wait => htw ▸ wait) hs
  case probe_at_sync =>
    exact probeAt_stateMove hft htw (by intro h0; rw [h0] at hc; simp [FinAckMove] at hc)
      (fun e => by revert hc e; cases row.state <;> cases row'.state <;> simp [FinAckMove]) hs h
  case listening_eq =>
    dsimp only [Fld.holds] at h ⊢
    rw [h, e1, e2]
  case ecn_sync =>
    have efin : row'.send.fin = row.send.fin := hs .sendFin (by decide) (by decide)
    have emax : row'.send.max = row.send.max := hs .sendMax (by decide) (by decide)
    have eiss : row'.send.iss = row.send.iss := hs .sendIss (by decide) (by decide)
    have ede : TcpLayerTier1.eceDataEnd row'.send = TcpLayerTier1.eceDataEnd row.send :=
      TcpLayerTier1.eceDataEnd_congr efin emax
    simp only [Fld.rowReads, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp,
      forall_eq, Part.Same, ne_eq, not_true_eq_false, false_implies, reduceCtorEq,
      not_false_eq_true, true_implies, true_and, and_true] at hs
    simp only [Fld.holds, ede, TcpLayerTier1.ecnReductionCeiling_congr eiss emax, hs, hft, htw, ne_eq] at h ⊢
    intro hf
    obtain ⟨e1', e2', e3, e4, e5, e6, e7, e8, e9, e10, e11⟩ := h hf
    have hG : (row.agreed.ecn = .On ∨ row'.state = .SynSent) →
        (row.agreed.ecn = .On ∨ row.state = .SynSent) :=
      fun g => g.imp id (fun h0 => by rw [e2] at h0; cases h0)
    exact ⟨e1', e2', e3, fun g => e4 (hG g), e5, e6, e7, e8, e9, e10, fun g => e11 (hG g)⟩
  case cubic_sync =>
    exact cubicSync_of_same hft htw (hs .cubic (by decide) (by decide))
      (hs .ccAlgorithm (by decide) (by decide)) (hs .congestion (by decide) (by decide))
      (hs .sendIss (by decide) (by decide)) (hs .sendUna (by decide) (by decide)) h
  case ka_owed_rxs_due =>
    exact kaOwedRxsDue_of_row_frame h (fun live => hft ▸ live) hs
  all_goals
    simp only [Fld.rowReads, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp,
      forall_eq, Part.Same, ne_eq, not_true_eq_false, false_implies, reduceCtorEq,
      not_false_eq_true, true_implies, true_and, and_true] at hs
    simpa only [Fld.holds, rowCongestionHistory, rowPreviousLoss, rowAvoidanceHistory,
      rowRepairHistory, keptPeerFin, EarlyLastNewest, hs, textStart, hft, htw, ne_eq] using h

/-- Field `f` needs its own proof across a FIN-WAIT-1 to FIN-WAIT-2 step that changes the parts
`changed` and keeps the log observers `kept`: it is touched (`Fld.Touched`), or it reads the state
and is not `finBlind`. -/
def Fld.TouchedFin (f : Fld) (changed : List Part) (kept : List Obs) : Bool :=
  f.Touched changed kept || (f.rowReads.contains .state && !f.finBlind)

/-- The parts of `f`'s row reads that need case work. -/
def Fld.rowOk (changed : List Part) (s s' : conn.State) (f : Fld) : Bool :=
  f.rowReads.all (fun p => decide (p ∉ changed)) ||
    (f.stateBlind && StateNeutral s && StateNeutral s' && NotIntoSynSent s s' &&
      f.rowReads.all (fun p => decide (p = .state) || decide (p ∉ changed))) ||
    (f.stateBlind && CrossingStates s s' &&
      f.rowReads.all (fun p => decide (p = .state) || decide (p ∉ changed)))

/-- Whether the step keeps `f`'s log reads: `f` is in `keptF`, or `f` is a
field of `Fld.swapFrames` and every group it reads is in `kept`. -/
def Fld.logKept (kept : List Obs) (keptF : List Fld) (f : Fld) : Bool :=
  decide (f ∈ keptF) || (f.swapFrames && f.logReads.all (fun o => decide (o ∈ kept)))

/-- Whether field `f` needs its own proof for a step from state `s` to `s'`
that changes the parts `changed`, keeps the groups `kept` and the log reads of
the fields `keptF`, and (when `acked`) leaves our SYN acknowledged. -/
def Fld.Needs (changed : List Part) (kept : List Obs) (keptF : List Fld) (acked : Bool)
    (s s' : conn.State) (f : Fld) : Bool :=
  !(f.offIn s') && !(acked && f.offAcked) && !(f.logKept kept keptF && f.rowOk changed s s')

end

/-- After `refine rowMatchesInc_of_states ... ?_`: one goal per field not vacuous in every
listed state, named by the field. -/
macro "fields_rest" : tactic =>
  `(tactic| (intro f hoff; cases f <;>
    first
    | exact absurd hoff (by decide)
    | (clear hoff; dsimp only [TcpLayerTopFrame.Fld.holds])))

end TcpLayerTopFrame
