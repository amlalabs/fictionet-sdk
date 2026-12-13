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
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Data.PhaseSelect.Plus
import TcpLayer.Lemmas.Data.Take.FindForCongr
import TcpLayer.Lemmas.Handshake.SynSent.Est.Arrive
import TcpLayer.Lemmas.Handshake.SynSent.Est.Text.Arrive.ArriveSynSentSynAckFinIn
import TcpLayer.Lemmas.Handshake.SynSent.Est.Text.Arrive.ArriveSynSentSynAckPast
import TcpLayer.Lemmas.Handshake.SynSent.Est.Text.Arrive.ArriveSynSentSynAckTextOut
import TcpLayer.Lemmas.Handshake.SynSent.Est.Text.Arrive.SynAckTextProcRowOk
import TcpLayer.Lemmas.Handshake.SynSent.Est.Text.SynAckOfferedReady
import TcpLayer.Lemmas.Handshake.SynSent.Process.PathRoomOkOfPlus
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Cookie.Tag

/-! # SYN-SENT `<SYN,ACK>` with URG, text or FIN: the arrival, by leaf

RFC 9293 section 3.10.7.3, SYN-SENT, fourth check: a `<SYN,ACK>` that
acknowledges our SYN and carries URG, text or FIN continues "at the sixth step
under Section 3.10.7.4" (URG), then the seventh (text) and the eighth (FIN).
With `win` the window our SYN offered (min(C, 65535), C the receive buffer),
the segment falls in exactly one leaf:

* `textOutLeaf`: no URG, text, and no FIN or a FIN at or past `win`
  (`arrive_synSent_synAck_textOut`; ESTABLISHED);
* `finInLeaf`: no URG, a FIN, the text and the FIN inside `win`
  (`arrive_synSent_synAck_finIn`; CLOSE-WAIT);
* `finZeroLeaf`: no URG, a FIN, no text and `win = 0`;
* `urgTextLeaf`: URG, text, no FIN;
* `urgZeroLeaf`: URG, no text, no FIN;
* `urgFinLeaf`: URG and FIN.

`synAckTextArriveOk_of`: `SynAckTextArriveOk` from the arrival of every leaf.
The first two are proved here and taken as such; the other four are inputs
(`SynAckLeafArriveOk` of their leaf): `finZero_arriveOk` proves the third,
`TcpLayerTopHandshakeSynSentEstTextUrg` the URG ones.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveUntaken
open TcpLayerArrive (ok_inj)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopHandshakeSynSentEstTextCompose

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

open TcpLayerTopHandshakeSynSentEstArrive (SynSentFactsOk SynAckReactOk)
open TcpLayerTopHandshakeSynSentEstTextArrive (SynWindowOk SynAckTextProcRowOk synWindowOk)

variable {M Bf Rn Rw Ow : Type}

/-- The native `<SYN,ACK>` branch that runs the text stage (ACK set and
acceptable, no RST, a SYN, a nonzero effective send MSS), the segment meeting
`P`. -/
def SynSentSynAckLeafGuard (mem : memory.Memory M Bf Rn Rw Ow) (time : Nat)
    (row : conn.Conn Bf Rn) (decoded : fictionet_proto_tcp.segment.Decoded) (bytes : Slice U8)
    (P : arrive.Seg → Prop) : Prop :=
  ((decoded.fields.flags &&& arrive.ACK) != 0#u8) = true ∧
  ((decoded.fields.flags &&& arrive.RST) != 0#u8) = false ∧
  ((decoded.fields.flags &&& arrive.SYN) != 0#u8) = true ∧
  (∀ ack, seq.lift_seq row.send.una decoded.fields.acknowledgment = ok ack →
    (((ack <= row.send.iss) || (ack > row.send.max)) ||
      TcpEffect.echoesUnsentAt row time
        (decoded.options.timestamps.map fun ts => (ts.value, ts.echo))) = false) ∧
  (∃ v : U64, arrive.Conn.send_mss_for mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst row decoded.options.mss
    (core.option.Option.is_some decoded.options.timestamps) = ok v ∧ v ≠ 0#u64) ∧
  (∀ sg, arrive.seg_of decoded (Slice.len bytes) = ok sg → P sg)

/-- The `<SYN,ACK>` of the leaf `P` (`P win sg`, `win` the window our SYN
offered) as an arrival step, in the shape of `SynAckTextArriveOk`. -/
def SynAckLeafArriveOk (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32) (P : Nat → arrive.Seg → Prop) : Prop :=
  ∀ {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {b : Bl} {at_ : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool},
    TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h →
    TargetsRow mem s b at_ row hasFin →
    row.state = .SynSent → row.send.iss.val < row.send.max.val →
    ¬ (row.timers.wake.val ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now ∧
      row.timers.wake < seq.FAR) →
    (∀ {proto dg src dst net bytes decoded},
      b = .Upward (.Transport proto dg) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      SynSentSynAckLeafGuard mem ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) row decoded bytes
        (P (min ((bufLaw laws).view row.recv_buffer.storage).length 65535))) →
    TcpLayerTopRowsInvPlusArriveSynSent.TakenArriveOblPlus mem laws config key cookieKey deviceMtu s l h now b

/-- `SynAckTextArriveOk` with the arrival taken over the carried relation
(`TakenArriveOblPlus`): the textual `<SYN,ACK>` is taken, never offered. -/
def SynAckTextTakenOk (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32) : Prop :=
  ∀ {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {b : Bl} {at_ : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool},
    TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h →
    TargetsRow mem s b at_ row hasFin →
    row.state = .SynSent → row.send.iss.val < row.send.max.val →
    ¬ (row.timers.wake.val ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now ∧
      row.timers.wake < seq.FAR) →
    (∀ {proto dg src dst net bytes decoded},
      b = .Upward (.Transport proto dg) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      TcpLayerTopHandshakeSynSentProcess.SynSentSynAckTextGuard mem
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) row decoded bytes) →
    TcpLayerTopRowsInvPlusArriveSynSent.TakenArriveOblPlus mem laws config key cookieKey deviceMtu s l h now b

/-- The plain arrival of a taken textual `<SYN,ACK>`. -/
theorem synAckTextArriveOk_of_taken (taken : (SynAckTextTakenOk cookieKey deviceMtu)) :
    (TcpLayerTopHandshakeSynSentProcess.SynAckTextArriveOk cookieKey deviceMtu) :=
  fun H target state sent quiet controls =>
    (TcpLayerTopRowsInvPlusArriveSynSent.arriveOblPlus_of_takenArriveOblPlus
      (taken H target state sent quiet controls)).toArriveObl

/-! ## The leaves -/

/-- No URG, text, and no FIN or a FIN at or past the window. -/
def textOutLeaf (win : Nat) (sg : arrive.Seg) : Prop :=
  ((sg.flags &&& arrive.URG) != 0#u8) = false ∧
  (((sg.flags &&& arrive.FIN) != 0#u8) = false ∨ win ≤ sg.text.val) ∧ 0 < sg.text.val

/-- No URG, a FIN, the text and the FIN inside the window. -/
def finInLeaf (win : Nat) (sg : arrive.Seg) : Prop :=
  ((sg.flags &&& arrive.URG) != 0#u8) = false ∧ ((sg.flags &&& arrive.FIN) != 0#u8) = true ∧
  sg.text.val < win

/-- No URG, a FIN, no text, and a zero window. -/
def finZeroLeaf (win : Nat) (sg : arrive.Seg) : Prop :=
  ((sg.flags &&& arrive.URG) != 0#u8) = false ∧ ((sg.flags &&& arrive.FIN) != 0#u8) = true ∧
  sg.text.val = 0 ∧ win = 0

/-- URG, text, no FIN. -/
def urgTextLeaf (_win : Nat) (sg : arrive.Seg) : Prop :=
  ((sg.flags &&& arrive.URG) != 0#u8) = true ∧ ((sg.flags &&& arrive.FIN) != 0#u8) = false ∧
  0 < sg.text.val

/-- URG, no text, no FIN. -/
def urgZeroLeaf (_win : Nat) (sg : arrive.Seg) : Prop :=
  ((sg.flags &&& arrive.URG) != 0#u8) = true ∧ ((sg.flags &&& arrive.FIN) != 0#u8) = false ∧
  sg.text.val = 0

/-- URG and FIN. -/
def urgFinLeaf (_win : Nat) (sg : arrive.Seg) : Prop :=
  ((sg.flags &&& arrive.URG) != 0#u8) = true ∧ ((sg.flags &&& arrive.FIN) != 0#u8) = true

/-- `arrive_synSent_synAck_textOut` as the arrival of its leaf. -/
theorem textOut_arriveOk (facts : (SynSentFactsOk cookieKey deviceMtu)) (react : (SynAckReactOk cookieKey deviceMtu)) (synw : (SynWindowOk cookieKey deviceMtu))
    (procRow : (SynAckTextProcRowOk cookieKey deviceMtu)) : (SynAckLeafArriveOk cookieKey deviceMtu) textOutLeaf :=
  fun rel target state sent quiet controls =>
    TcpLayerTopHandshakeSynSentEstTextArrive.arrive_synSent_synAck_textOut rel target state sent
      quiet controls facts react synw procRow

/-- `arrive_synSent_synAck_finIn` as the arrival of its leaf. -/
theorem finIn_arriveOk (facts : (SynSentFactsOk cookieKey deviceMtu)) (react : (SynAckReactOk cookieKey deviceMtu)) (synw : (SynWindowOk cookieKey deviceMtu))
    (procRow : (SynAckTextProcRowOk cookieKey deviceMtu)) : (SynAckLeafArriveOk cookieKey deviceMtu) finInLeaf :=
  fun rel target state sent quiet controls =>
    TcpLayerTopHandshakeSynSentEstTextArrive.arrive_synSent_synAck_finIn rel target state sent
      quiet controls facts react synw procRow

/-- `arrive_synSent_synAck_past` as the arrival of the FIN with no text on a
zero window. -/
theorem finZero_arriveOk (facts : (SynSentFactsOk cookieKey deviceMtu)) (react : (SynAckReactOk cookieKey deviceMtu)) (synw : (SynWindowOk cookieKey deviceMtu))
    (procRow : (SynAckTextProcRowOk cookieKey deviceMtu)) : (SynAckLeafArriveOk cookieKey deviceMtu) finZeroLeaf :=
  fun rel target state sent quiet controls =>
    TcpLayerTopHandshakeSynSentEstTextArrive.arrive_synSent_synAck_past rel target state sent
      quiet
      (fun hb ha hn hd hdec => by
        obtain ⟨g1, g2, g3, g4, g5, g6⟩ := controls hb ha hn hd hdec
        exact ⟨g1, g2, g3, g4, g5, fun sg hsg => by
          obtain ⟨u, f, t0, w0⟩ := g6 sg hsg
          exact ⟨u, Or.inr (by omega), Or.inr ⟨f, w0⟩⟩⟩)
      facts react synw procRow

/-! ## The composition -/

/-- A `<SYN,ACK>` with URG, text or FIN falls in one of the six leaves. -/
theorem leaf_cases (win : Nat) (sg : arrive.Seg)
    (textual : TcpLayerTopHandshakeSynSentEstText.Textual sg = true) :
    textOutLeaf win sg ∨ finInLeaf win sg ∨ finZeroLeaf win sg ∨ urgTextLeaf win sg ∨
      urgZeroLeaf win sg ∨ urgFinLeaf win sg := by
  unfold TcpLayerTopHandshakeSynSentEstText.Textual at textual
  cases hu : ((sg.flags &&& arrive.URG) != 0#u8) <;>
    cases hf : ((sg.flags &&& arrive.FIN) != 0#u8) <;>
    simp only [hu, hf, Bool.false_or, Bool.or_false, Bool.true_or, Bool.or_true,
      decide_eq_true_eq] at textual
  · have pos : 0 < sg.text.val := textual
    exact Or.inl ⟨hu, Or.inl hf, pos⟩
  · by_cases lt : sg.text.val < win
    · exact Or.inr (Or.inl ⟨hu, hf, lt⟩)
    · by_cases pos : 0 < sg.text.val
      · exact Or.inl ⟨hu, Or.inr (by omega), pos⟩
      · exact Or.inr (Or.inr (Or.inl ⟨hu, hf, by omega, by omega⟩))
  · by_cases pos : 0 < sg.text.val
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hu, hf, pos⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hu, hf, by omega⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hu, hf⟩))))

/-- `SynAckTextArriveOk` from the arrival of every leaf: the two proved here
(`textOut_arriveOk`, `finIn_arriveOk`, their window input from `synWindowOk`)
and the four named ones. -/
theorem synAckTextArriveOk_of (facts : (SynSentFactsOk cookieKey deviceMtu)) (react : (SynAckReactOk cookieKey deviceMtu))
    (procRow : (SynAckTextProcRowOk cookieKey deviceMtu))
    (finZero : (SynAckLeafArriveOk cookieKey deviceMtu) finZeroLeaf) (urgText : (SynAckLeafArriveOk cookieKey deviceMtu) urgTextLeaf)
    (urgZero : (SynAckLeafArriveOk cookieKey deviceMtu) urgZeroLeaf) (urgFin : (SynAckLeafArriveOk cookieKey deviceMtu) urgFinLeaf) :
    (SynAckTextTakenOk cookieKey deviceMtu) := by
  intro M Bf Rn Rw Ow mem laws config key s l h now b at_ row hasFin rel target state sent quiet
    controls
  by_cases found : ∃ proto dg src dst net bytes decoded,
      b = .Upward (.Transport proto dg) ∧
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) ∧
      network_of src dst = ok (some net) ∧
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes ∧
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded)
  · obtain ⟨proto0, dg0, src0, dst0, net0, bytes0, decoded0, hb0, ha0, hn0, hd0, hdec0⟩ := found
    -- Every reading of `b` is this one, so a fact of its segment is the guard's.
    have lift : ∀ (Q : arrive.Seg → Prop),
        (∀ sg, arrive.seg_of decoded0 (Slice.len bytes0) = ok sg → Q sg) →
        ∀ {proto dg src dst net bytes decoded},
          b = .Upward (.Transport proto dg) →
          fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
          network_of src dst = ok (some net) →
          fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
          fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
          SynSentSynAckLeafGuard mem ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) row decoded bytes Q := by
      intro Q hQ proto dg src dst net bytes decoded hb ha hn hd hdec
      have same := hb0.symm.trans hb
      cases same
      rw [ha0] at ha
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj ha)
      rw [hn0] at hn
      obtain rfl := Option.some.inj (ok_inj hn)
      rw [hd0] at hd
      obtain rfl := ok_inj hd
      rw [hdec0] at hdec
      have sameDecoded := ok_inj hdec
      cases sameDecoded
      obtain ⟨g1, g2, g3, g4, g5, -⟩ := controls hb0 ha0 hn0 hd0 hdec0
      exact ⟨g1, g2, g3, g4, g5, hQ⟩
    obtain ⟨_, _, _, dataFits, _⟩ :=
      TcpLayerTopDataTake.decode_received_ok_bounds net0 bytes0 decoded0 hdec0
    obtain ⟨sg, segment, -⟩ := TcpLayerTopCloseArriveUntaken.seg_of_spec decoded0 bytes0 dataFits
    have onlySeg : ∀ (Q : arrive.Seg → Prop), Q sg →
        ∀ sg', arrive.seg_of decoded0 (Slice.len bytes0) = ok sg' → Q sg' := by
      intro Q hq sg' hsg'
      rw [segment] at hsg'
      obtain rfl := ok_inj hsg'
      exact hq
    have textual := (controls hb0 ha0 hn0 hd0 hdec0).2.2.2.2.2 sg segment
    rcases leaf_cases (min ((bufLaw laws).view row.recv_buffer.storage).length 65535) sg textual
      with leaf | leaf | leaf | leaf | leaf | leaf
    · exact textOut_arriveOk facts react synWindowOk procRow rel target state sent quiet
        (lift _ (onlySeg _ leaf))
    · exact finIn_arriveOk facts react synWindowOk procRow rel target state sent quiet
        (lift _ (onlySeg _ leaf))
    · exact finZero rel target state sent quiet (lift _ (onlySeg _ leaf))
    · exact urgText rel target state sent quiet (lift _ (onlySeg _ leaf))
    · exact urgZero rel target state sent quiet (lift _ (onlySeg _ leaf))
    · exact urgFin rel target state sent quiet (lift _ (onlySeg _ leaf))
  · -- `b` is no TCP datagram this host decodes: every guard holds vacuously.
    exact finZero rel target state sent quiet
      (fun hb ha hn hd hdec => (found ⟨_, _, _, _, _, _, _, hb, ha, hn, hd, hdec⟩).elim)

end TcpLayerTopHandshakeSynSentEstTextCompose

#print axioms TcpLayerTopHandshakeSynSentEstTextCompose.textOut_arriveOk
#print axioms TcpLayerTopHandshakeSynSentEstTextCompose.finIn_arriveOk
#print axioms TcpLayerTopHandshakeSynSentEstTextCompose.finZero_arriveOk
#print axioms TcpLayerTopHandshakeSynSentEstTextCompose.leaf_cases
#print axioms TcpLayerTopHandshakeSynSentEstTextCompose.synAckTextArriveOk_of
#print axioms TcpLayerTopHandshakeSynSentEstTextCompose.synAckTextArriveOk_of_taken
