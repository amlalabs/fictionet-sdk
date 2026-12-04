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
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Close.Arrive.Common.CannotReopen
import TcpLayer.Lemmas.Close.Arrive.Spec.ReopenFromTimeWaitFrameSpec
import TcpLayer.Lemmas.Close.Arrive.Spec.ReopenFromTimeWaitSpec
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Dispatch.AcceptSynZero
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Lemmas.Alive.HeardOff

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopCloseSpec TcpLayerTopCloseArriveSpec
open TcpLayerTopCloseArriveUntaken

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveCommon

private theorem foldl_onesAdd_lt (ws : List Nat) (hws : ∀ w ∈ ws, w < 65536) :
    ∀ acc < 65536, ws.foldl onesAdd acc < 65536 := by
  induction ws with
  | nil => intro acc hacc; exact hacc
  | cons w rest ih =>
    intro acc hacc
    exact ih (fun u hu => hws u (List.mem_cons_of_mem _ hu))
      (onesAdd acc w) (onesAdd_lt acc w hacc (hws w (List.mem_cons_self ..)))

/-! ## `decode_received_ok_spec_facts` and `below_transport_exact` -/

/-- Exact `TcpProtoSpec.Segment` and `TcpSegmentRfc.Rep` facts extracted from
`segment.decode net bytes = ok (.Ok decoded)` and `arrive.seg_of`. -/
theorem decode_ok_spec_facts {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg}
    (hdec : fictionet_proto_tcp.segment.decode net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok seg) :
    ∃ segSpec : TcpProtoSpec.Segment,
      TcpProtoSpec.decode (TcpSegmentRfc.netOf net) (tcpOcts bytes.val) = .ok segSpec ∧
      Received (netSwap (TcpSegmentRfc.netOf net)) (tcpOcts bytes.val) (.accept segSpec) ∧
      TcpSegmentRfc.hdrOf decoded.fields = segSpec.header ∧
      TcpSegmentRfc.Rep decoded.options segSpec.options ∧
      segSpec.data = tcpOcts (bytes.val.drop (4 * decoded.fields.data_offset.val)) ∧
      seg.flags = decoded.fields.flags ∧
      seg.seq = decoded.fields.sequence ∧
      seg.ack = decoded.fields.acknowledgment ∧
      seg.window = decoded.fields.window ∧
      seg.text.val = segSpec.data.length ∧
      seg.stamps = (decoded.options.timestamps.map fun ts => (ts.value, ts.echo)) ∧
      segSpec.header.flags = TcpProtoSpec.Flags.ofNat seg.flags.val ∧
      segSpec.header.seq = UInt32.ofNat seg.seq.val ∧
      segSpec.header.ack = UInt32.ofNat seg.ack.val ∧
      segSpec.header.window = UInt16.ofNat seg.window.val ∧
      segSpec.header.srcPort = UInt16.ofNat decoded.fields.source_port.val ∧
      segSpec.header.dstPort = UInt16.ofNat decoded.fields.destination_port.val := by
  have hspec := TcpSegmentRfc.decode_spec net bytes
  rw [hdec, Aeneas.Std.WP.spec_ok] at hspec
  cases hd : TcpProtoSpec.decode (TcpSegmentRfc.netOf net) (TcpSegmentRfc.tb bytes.val) with
  | error _ => simp [TcpSegmentRfc.DecOut, hd] at hspec
  | ok segSpec =>
    simp only [TcpSegmentRfc.DecOut, hd] at hspec
    obtain ⟨hhdr, hrep, hdata⟩ := hspec
    have htb : TcpSegmentRfc.tb bytes.val = tcpOcts bytes.val := rfl
    rw [htb] at hd
    have hrec0 : Received (TcpSegmentRfc.netOf net) (tcpOcts bytes.val) (.accept segSpec) := by
      have hiff := (TcpProtoSpec.Wire.decode_ok_iff _ _ _).mp hd
      obtain ⟨h1, h2, h3, h4, h5, os, hos, hseq⟩ := hiff
      rw [hseq]
      refine ⟨h1, h2, h3, h4, h5, rfl, rfl, ?_⟩
      exact TcpProtoSpec.Wire.tolerated_of_parse _ _ hos
    obtain ⟨_, _, _, h4do, _⟩ := decode_ok_hdr_facts hdec
    obtain ⟨seg0, hseg0, hseq, hack, hfl, hwin, _, _, htxt, hstmp⟩ := seg_of_spec decoded bytes h4do
    rw [hseg] at hseg0
    obtain rfl := Result.ok_injective hseg0
    have hdlen : segSpec.data.length = bytes.val.length - 4 * decoded.fields.data_offset.val := by
      rw [hdata]; simp [TcpSegmentRfc.tb, List.length_drop]
    have hhdr_fields :
        segSpec.header.flags = TcpProtoSpec.Flags.ofNat decoded.fields.flags.val ∧
        segSpec.header.seq = UInt32.ofNat decoded.fields.sequence.val ∧
        segSpec.header.ack = UInt32.ofNat decoded.fields.acknowledgment.val ∧
        segSpec.header.window = UInt16.ofNat decoded.fields.window.val ∧
        segSpec.header.srcPort = UInt16.ofNat decoded.fields.source_port.val ∧
        segSpec.header.dstPort = UInt16.ofNat decoded.fields.destination_port.val := by
      rw [← hhdr]; simp [TcpSegmentRfc.hdrOf]
    have hstmp' : seg.stamps = (decoded.options.timestamps.map fun ts => (ts.value, ts.echo)) := by
      rw [hstmp]; cases decoded.options.timestamps <;> rfl
    refine ⟨segSpec, hd, received_netSwap hrec0, hhdr, hrep, hdata,
      hfl, hseq, hack, hwin, by rw [htxt, hdlen], hstmp',
      by rw [hfl]; exact hhdr_fields.1,
      by rw [hseq]; exact hhdr_fields.2.1,
      by rw [hack]; exact hhdr_fields.2.2.1,
      by rw [hwin]; exact hhdr_fields.2.2.2.1,
      hhdr_fields.2.2.2.2.1, hhdr_fields.2.2.2.2.2⟩

section liveTw
variable {B E : Type}
variable (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
variable (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The native reopen saves the probe state carried by the live TIME-WAIT row. -/
theorem TwPreserved.saved_probe_clear {r0 live opened : conn.Conn B E} {now : U64}
    {read : core.convert.AsRef B (Slice U8)} {write : core.convert.AsMut B (Slice U8)}
    {lwB : PoolProofs.Lawful read write} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : arrive.Seg} {ends : conn.Ends} {saved : conn.Incarnation}
    (kept : TwPreserved r0 live now)
    (frame : ReopenNativeFacts lwB live opened decoded seg ends now)
    (stored : opened.reopen.saved = some saved)
    (clear : r0.incarnation.keep_alive_owed = .No) : saved.keep_alive_owed = .No :=
  frame.saved_probe_clear stored (kept.probe_clear clear)

theorem reopen_timestamps_readback
    {read : core.convert.AsRef B (Slice U8)} {write : core.convert.AsMut B (Slice U8)}
    {lwB : PoolProofs.Lawful read write}
    {row live next : conn.Conn B E} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : arrive.Seg} {ends : conn.Ends} {now : U64}
    (frame : TwPreserved row live now)
    (opened : ReopenNativeFacts lwB live next decoded seg ends now)
    {prior : List (Ev Msg)} (syn : Rx) (more : RecvMore)
    (ts : row.settings.offer_timestamps = (Settings.read {} (entries prior)).timestamps) :
    next.settings.offer_timestamps =
      (Settings.read {} (entries (reopenCarried prior syn more))).timestamps := by
  have native := congrArg conn.Settings.offer_timestamps (opened.settings.trans frame.settings)
  have model := congrArg Settings.timestamps (reopenCarried_read {} prior syn more)
  exact native.trans (ts.trans model.symm)

theorem reopen_no_send_room_of_zero
    (row : conn.Conn B E) (decoded : fictionet_proto_tcp.segment.Decoded) (seg : arrive.Seg)
    (segment : TcpProtoSpec.Segment) (length : Usize)
    (rep : TcpSegmentRfc.Rep decoded.options segment.options)
    (decodedSeg : arrive.seg_of decoded length = ok seg)
    (zero : min (TcpLayerTier1.peerSendMss row.ends.network decoded.options.mss)
        (TcpLayerTier1.ownMss row.ends.network) -
      (if row.settings.offer_timestamps && seg.stamps.isSome then 12 else 0) = 0) :
    noSendRoom (tsUsedWith row.settings.offer_timestamps segment) segment = true := by
  have localRoom : 12 < TcpLayerTier1.ownMss row.ends.network := by
    cases row.ends.network <;> simp [TcpLayerTier1.ownMss, conn.MSS_V4, conn.MSS_V6]
  have reduction : (if row.settings.offer_timestamps && seg.stamps.isSome then 12 else 0) ≤ 12 := by
    split <;> omega
  cases mss : decoded.options.mss with
  | none =>
    have defaultRoom : 12 < TcpLayerTier1.peerSendMss row.ends.network none := by
      cases row.ends.network <;> simp [TcpLayerTier1.peerSendMss, conn.DEFAULT_MSS_V4, conn.DEFAULT_MSS_V6]
    rw [mss] at zero
    omega
  | some mssValue =>
    obtain ⟨mssMember, timestampPresent⟩ :=
      TcpLayerDispatch.decoded_mss_ts decoded segment length seg rep decodedSeg
    refine List.any_eq_true.mpr ⟨mssValue.val, mssMember mssValue mss, decide_eq_true ?_⟩
    rw [mss] at zero
    change min mssValue.val (TcpLayerTier1.ownMss row.ends.network) - _ = 0 at zero
    unfold synHdrSize tsUsedWith
    by_cases stamps : (row.settings.offer_timestamps && seg.stamps.isSome) = true
    · obtain ⟨offer, present⟩ := Bool.and_eq_true_iff.mp stamps
      have nonempty : segment.tsValues.isEmpty = false := by
        cases values : segment.tsValues with
        | nil => exact absurd values (timestampPresent present)
        | cons => rfl
      simp only [nonempty, offer, Bool.not_false, Bool.and_self, ↓reduceIte]
      simp only [stamps, ↓reduceIte] at zero
      omega
    · simp only [stamps, Bool.false_eq_true, ↓reduceIte] at zero
      split <;> omega

private theorem idle_on_spec_local (c : conn.Conn B E) :
    alive.Conn.idle_on iR iM eR eM c =
      ok (match c.incarnation.idle with | .Off => false | .On => true) := by
  unfold alive.Conn.idle_on; cases hid : c.incarnation.idle <;> simp [hid]

theorem heard_timeWait_live_spec (c : conn.Conn B E) (now1 : U64)
    (htw : c.incarnation.state = conn.State.TimeWait) (hnow : c.now = now1) :
    ∃ c2, alive.Conn.heard iR iM eR eM c now1 = ok c2 ∧
      TwPreserved c c2 now1 := by
  unfold alive.Conn.heard
  rw [idle_on_spec_local, bind_ok]
  cases hid : c.incarnation.idle with
  | Off =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨{ c with incarnation := { c.incarnation with last_keep_alive := seq.FAR } },
      TcpLayerAliveHeardOff.off_branch iR iM eR eM c, ⟨htw, hnow, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Iff.rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, rfl, id, rfl, rfl, rfl, rfl⟩⟩
  | On =>
    simp only [↓reduceIte]
    let c_h : conn.Conn B E :=
      { c with
        incarnation.keep_alive_owed := conn.KeepAlive.No,
        incarnation.probes_unanswered := 0#u8,
        incarnation.last_heard := now1,
        incarnation.keep_alive_from := now1, incarnation.last_keep_alive := seq.FAR }
    obtain ⟨idl, w, harm, -, -⟩ := arm_idle_general_spec iR iM eR eM c_h
    exact ⟨_, harm, ⟨htw, hnow, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Iff.rfl, rfl, rfl, rfl, rfl, rfl, Nat.zero_le _, rfl, fun _ => rfl, rfl, rfl, rfl, rfl⟩⟩

end liveTw

#print axioms TcpLayerTopCloseArriveCommon.decode_ok_spec_facts
end TcpLayerTopCloseArriveCommon
