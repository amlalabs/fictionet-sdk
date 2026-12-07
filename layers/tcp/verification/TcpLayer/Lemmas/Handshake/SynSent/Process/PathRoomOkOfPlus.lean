import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Handshake.Host.Specs.CallOpenActiveRefusedListen
import TcpLayer.Lemmas.Handshake.SynSent.Est.Arrive
import TcpLayer.Lemmas.Handshake.SynSent.Est.Text.SynAckOfferedReady
import TcpLayer.Lemmas.Handshake.SynSent.Folded.ArriveSynSentQuietOfStampsOff
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Seq.Min64
import TcpLayer.Effect.Conn.SynTimestampOffer

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveUntaken
open TcpLayerTopHandshakeSynSentFolded
open TcpLayerTopHandshakeArriveDispatch (take_eq_take_general_of_phase1)
open TcpLayerTopHandshakeSpecs (step_noop_event step_noop_event_with)
open TcpLayerTopHandshakeRowSpecs (tcpTopRel_of_rowsEquiv tcpTopRel_of_rowsEquiv_with)
open TcpLayerTopHandshakeSynSentEstArrive (SynSentSynAckBareGuard SynSentFactsOk SynAckReactOk)
open TcpLayerTopHandshakeSynSentEstText (Textual)
open TcpLayerStepClock (effNow)

set_option autoImplicit false

namespace TcpLayerTopHandshakeSynSentProcess

open TcpLayerArrive (ok_inj)

/-! # SYN-SENT arrivals that process a peer SYN (RFC 9293 3.10.7.3, fourth check)

A quiet SYN-SENT row whose SYN was sent takes a segment with SYN set, RST
clear and, when ACK is set, an acceptable ACK (`SynSentProcessGuard`). The
native `arrive.Conn.arrive_syn_sent` then splits on the effective send MSS
(`send_mss_for`, RFC 9293 3.7.1) and on ACK:

* nonzero MSS, ACK: the row becomes ESTABLISHED, bare
  (`arrive_synSent_synAck_bare`) or with URG, text or FIN (the named
  `SynAckTextArriveOk`);
* nonzero MSS, no ACK: the crossing SYN, the row becomes SYN-RECEIVED
  (`arrive_synSent_crossing`);
* zero MSS with room in the reset ring: the reset, with the abort when ACK is
  set (`arrive_synSent_zeroMss_synAck`, `arrive_synSent_zeroMss_bare`);
* zero MSS with a full reset ring: the offer stays untaken
  (`arrive_synSent_zeroMss_full`, through `listen_syn_would_owe_reset`).

`arrive_synSent_process` is that split. `synSentRemainder_of` gives
`SynSentRemainder` from it, the unsent arm and case e (timers due at the
arrival clock: `TcpLayerTopHandshakeSynSentDue.arrive_synSent_due` ticks the
row first, then this split runs on the ticked row).
-/

/-! ## The effective send MSS is always computed -/

/-- `send_mss_for` returns on every row, MSS option and Timestamps flag. -/
theorem send_mss_for_total {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (mss : Option U16) (stamps : Bool) :
    ∃ v : U64, arrive.Conn.send_mss_for bR bM eR eM c mss stamps = ok v := by
  have step : ∀ {α β : Type} {x : Result α} {f : α → Result β},
      (∃ a, x = ok a) → (∀ a, ∃ b, f a = ok b) → ∃ b, Aeneas.Std.bind x f = ok b := by
    intro α β x f hx hf
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, hb⟩ := hf a
    exact ⟨b, by rw [bind_ok]; exact hb⟩
  have least : ∀ a b : U64, ∃ m : U64, seq.min64 a b = ok m := by
    intro a b
    simp only [TcpEffect.min64_eq, TcpEffect.lesser]
    split <;> exact ⟨_, rfl⟩
  unfold arrive.Conn.send_mss_for
  refine step (by split <;> exact ⟨_, rfl⟩) ?_
  rintro ⟨n, v6⟩
  try dsimp only
  refine step (by split <;> (try split) <;> exact ⟨_, rfl⟩) ?_
  intro peer
  refine step (by rewrite [conn.Conn.syn_timestamp_offer_eq]; split <;> exact ⟨_, rfl⟩) ?_
  intro offered
  refine step (by split <;> exact ⟨_, rfl⟩) ?_
  intro options
  refine step (by
    unfold arrive.Conn.receive_mss
    refine step (by split <;> exact ⟨_, rfl⟩) ?_
    intro six
    split <;> exact ⟨_, rfl⟩) ?_
  intro own
  refine step (least peer own) ?_
  intro first
  refine step (least first _) ?_
  intro second
  exact ⟨_, rfl⟩

/-! ## The SYN,ACK with URG, text or FIN -/

variable {M Bf Rn Rw Ow : Type}

/-- The native SYN,ACK branch that runs the text stage: ACK set and
acceptable, no RST, a SYN, a nonzero effective send MSS, and URG, text or FIN
(`Textual`). -/
def SynSentSynAckTextGuard (mem : memory.Memory M Bf Rn Rw Ow)
    (row : conn.Conn Bf Rn) (decoded : fictionet_proto_tcp.segment.Decoded) (bytes : Slice U8) :
    Prop :=
  ((decoded.fields.flags &&& arrive.ACK) != 0#u8) = true ∧
  ((decoded.fields.flags &&& arrive.RST) != 0#u8) = false ∧
  ((decoded.fields.flags &&& arrive.SYN) != 0#u8) = true ∧
  (∀ ack, seq.lift_seq row.send.una decoded.fields.acknowledgment = ok ack →
    ((ack <= row.send.iss) || (ack > row.send.max)) = false) ∧
  (∃ v : U64, arrive.Conn.send_mss_for mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst row decoded.options.mss
    (core.option.Option.is_some decoded.options.timestamps) = ok v ∧ v ≠ 0#u64) ∧
  (∀ sg, arrive.seg_of decoded (Slice.len bytes) = ok sg → Textual sg = true)

/-- The SYN,ACK with URG, text or FIN as an
arrival step, in the shape of `arrive_synSent_synAck_bare`. -/
def SynAckTextArriveOk : Prop :=
  ∀ {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {b : Bl} {at_ : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool},
    TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws config key s l h →
    TargetsRow mem s b at_ row hasFin →
    row.state = .SynSent → row.send.iss.val < row.send.max.val →
    ¬ (row.timers.wake.val ≤ (tcpHostForm config.receive_bytes key).clock l now ∧
      row.timers.wake < seq.FAR) →
    (∀ {proto dg src dst net bytes decoded},
      b = .Upward (.Transport proto dg) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      SynSentSynAckTextGuard mem row decoded bytes) →
    ArriveObl mem laws config key s l h now b

/-- A SYN-SENT row's learned path MSS leaves room past the Timestamps option. -/
def PathRoomOk (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (config : memory.Config) (key : Array U8 32#usize) : Prop :=
  ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {slot : Usize} {row : conn.Conn Bf Rn},
    TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws config key s l h → SlotSome mem s slot row →
    row.state = .SynSent → 12 < row.send_cold.path_mss.val

/-- `PathRoomOk` from the row records: the path facts of the selected row's last
log (`RowPathCong.path_floor12`; native accepts no path MTU below the IP minimum,
so a learned raw MSS is at least 28, and before any it is `FAR`). -/
theorem pathRoomOk_of_plus {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Array U8 32#usize} :
    PathRoomOk mem laws config key := by
  intro s l h slot row H selected state
  obtain ⟨cs, _, rowsPlus, _, _⟩ := H.witness
  have four : HasFourTuple row.state := by rw [state]; trivial
  obtain ⟨inc, last, _, _⟩ :=
    TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc rowsPlus.rows selected four
  exact (rowsPlus.path selected last).path_floor12 four (by rw [state]; exact conn.State.noConfusion)

/-- A quiet SYN-SENT row whose SYN was sent, of a host of the carried relation,
has no Timestamps in use: its `SynSentFacts` against its record's last log, from
the records of the witness, carry `agreed.stamps = Off`. -/
theorem stampsOff_of_plus
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {at_ : Usize} {row : conn.Conn Bf Rn} (facts : SynSentFactsOk)
    (H : TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws config key s l h)
    (slot : SlotSome mem s at_ row) (state : row.state = .SynSent)
    (sent : row.send.iss.val < row.send.max.val) :
    row.agreed.stamps = .Off := by
  obtain ⟨cs, reads, rows, _, _, records⟩ := H.witness_records
  have four : HasFourTuple row.state := by rw [state]; trivial
  obtain ⟨inc, last, matched, _⟩ := TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc rows slot four
  obtain ⟨init, list⟩ := List.getLast?_eq_some_iff.mp last
  exact (facts H.toRel reads rows records slot state sent list matched).1.stamps_off

/-- `SynSentStampsOff` from the records of every witness (`records`): a quiet SYN-SENT
row's `SynSentFacts` against its record's last log carry `agreed.stamps = Off`. -/
theorem synSentStampsOff_of_records
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize} (facts : SynSentFactsOk)
    (records : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      {cs : Nat → List (Inc Msg)},
      TcpTopRel mem laws config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInv mem laws config key s cs l →
      TcpLayerTopRowsInvPlus.RecordsInv laws s cs) :
    SynSentStampsOff mem laws config key := by
  intro base l h cs at_ row rel reads rows slot state sent
  have four : HasFourTuple row.state := by rw [state]; trivial
  obtain ⟨inc, last, matched, _⟩ := TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc rows slot four
  obtain ⟨init, list⟩ := List.getLast?_eq_some_iff.mp last
  exact (facts rel reads rows (records rel reads rows) slot state sent list matched).1.stamps_off

/-! ## The split -/

/-- The leaves' `controls` premise from the one decoded segment: every
decoding of the same datagram is this one. -/
theorem same_decoded {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded}
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (datagram : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (P : Slice U8 → fictionet_proto_tcp.segment.Decoded → Prop) (holds : P bytes decoded) :
    ∀ {proto' : U8} {dg' : fictionet_interface_datagrams.Datagram (Slice U8)}
      {src' dst' : fictionet_core.addresses.Address} {net' : fictionet_proto_tcp.segment.Network}
      {bytes' : Slice U8} {decoded' : fictionet_proto_tcp.segment.Decoded},
      ((.Upward (.Transport proto dg) : Bl)) = .Upward (.Transport proto' dg') →
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg' = ok (src', dst') →
      network_of src' dst' = ok (some net') →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg' = ok bytes' →
      fictionet_proto_tcp.segment.decode_received net' bytes' = ok (.Ok decoded') →
      P bytes' decoded' := by
  intro proto' dg' src' dst' net' bytes' decoded' transport addresses' network' datagram' decode'
  have sameDatagram : dg' = dg := by cases transport; rfl
  subst dg'
  rw [addresses] at addresses'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj addresses')
  rw [network] at network'
  obtain rfl := Option.some.inj (TcpLayerArrive.ok_inj network')
  rw [datagram] at datagram'
  obtain rfl := TcpLayerArrive.ok_inj datagram'
  rw [decode] at decode'
  have sameDecode : decoded = decoded' := by
    have equal := TcpLayerArrive.ok_inj decode'
    cases equal
    rfl
  subst decoded'
  exact holds

#print axioms send_mss_for_total
#print axioms stampsOff_of_plus
#print axioms synSentStampsOff_of_records
end TcpLayerTopHandshakeSynSentProcess
