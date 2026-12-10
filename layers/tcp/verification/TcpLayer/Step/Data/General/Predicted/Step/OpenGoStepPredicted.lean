import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Out
import TcpLayer.Lemmas.Data.General.Predicted
import TcpLayer.Lemmas.Data.General.Predicted.Fall
import TcpLayer.Lemmas.Data.General.Predicted.Step.SynAckedOfRows
import TcpLayer.Lemmas.Data.General.RowWith
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopDataHostBurst
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralGo

set_option autoImplicit false

namespace TcpLayerTopDataGeneralPredictedStep

variable {cookieKey : Option TcpCookieKey}

open TcpLayerTopDataGeneralPredictedFall TcpLayerTopDataGeneralPredicted
  TcpLayerTopDataGeneralPredictedGeneral

section

variable {cookieKey : Option TcpCookieKey}
variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- On the header-predicted branches `arrive_open` answers `None`, and the
general path's ACK check answers `Go` on the same row and segment. -/
theorem arrive_open_predicted_go
    {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {a : Agreed} {p : List Event} {rs : ReceiveState}
    (c x : conn.Conn B E) (r : arrive.Reply) (seg : arrive.Seg) (bytes : Slice U8)
    (henv : OpenEnv lwB lwE c a p rs)
    (hsyn : c.state = .Established → c.send.una ≠ c.send.iss) (htxt : seg.text.val ≤ 65535)
    (hp : (∃ w rm, PredData iR iM eR eM c seg w rm) ∨ (∃ ack, PredAck iR iM eR eM c seg ack))
    (h : arrive.Conn.arrive_open iR iM eR eM c seg bytes = ok (r, x)) :
    r = .None ∧ ∃ c2, arrive.Conn.arrive_ack_with iR iM eR eM c seg
      (Array.repeat 4#usize { left := 0#u32, right := 0#u32 }) 0#u8 = ok (.Go, c2) := by
  rcases hp with ⟨w, rm, hd⟩ | ⟨ack, ha⟩
  · obtain ⟨hr, hgo, -⟩ := arrive_open_predicted_data_eq_general iR iM eR eM c x r seg bytes w rm
      henv.next_lo henv.next_lim henv.wnd_le henv.iss_lo henv.iss_le_una henv.una_le_max
      henv.max_lim henv.send_shift hd.head.state hd.head.flags hd.head.seq hd.head.early
      hd.head.fin hd.head.idle hd.head.keep_alive hd.head.snd_wnd hd.head.seg_wnd hd.head.stamps hd.head.paws
      hd.text hd.ack hd.window hd.text_le_window hd.room hd.text_le_room htxt h
    exact ⟨hr, hgo⟩
  · obtain ⟨hr, hgo, -⟩ := arrive_open_predicted_ack_eq_general iR iM eR eM c x r seg bytes ack
      henv.next_lo henv.next_lim henv.wnd_le henv.iss_lo henv.iss_le_una henv.una_le_max
      henv.max_lim henv.send_shift ha.head.state (hsyn ha.head.state) ha.head.flags
        ha.head.seq ha.head.early
      ha.head.fin ha.head.idle ha.head.keep_alive ha.head.snd_wnd ha.head.seg_wnd ha.head.stamps ha.head.paws
      ha.no_text ha.lift ha.advances ha.within h
    exact ⟨hr, hgo⟩

/-- `arrive_open_with` on an open row, with neither SACK blocks under <ACK>
on a SACK row nor CE on an ECN row, answers what `arrive_open_general_with`
with no SACK blocks and no CE mark answers, once `arrive_open` has answered:
the `hroute` premise of `TcpLayerTopDataGeneralGoHost.take_general_go_row`
for every such segment, the header-predicted ones included. -/
theorem route_plain
    {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {a : Agreed} {p : List Event} {rs : ReceiveState}
    (c x : conn.Conn B E) (r : arrive.Reply) (decoded : fictionet_proto_tcp.segment.Decoded)
    (seg : arrive.Seg) (bytes : Slice U8) (ce twOffers : Bool)
    (henv : OpenEnv lwB lwE c a p rs)
    (hsyn : c.state = .Established → c.send.una ≠ c.send.iss) (htxt : seg.text.val ≤ 65535)
    (hsel : (((match c.agreed.sack with | .On => true | .Off => false) &&
            decide (decoded.options.sack_len > 0#u8) &&
            ((seg.flags &&& arrive.ACK) != 0#u8)) ||
          (ce && (match c.agreed.ecn with | .On => true | .Off => false))) = false)
    (h : arrive.Conn.arrive_open iR iM eR eM c seg bytes = ok (r, x)) :
    arrive.Conn.arrive_open_with iR iM eR eM c decoded seg bytes ce twOffers =
      arrive.Conn.arrive_open_general_with iR iM eR eM c seg bytes
        (Array.repeat 4#usize { left := 0#u32, right := 0#u32 }) 0#u8 false := by
  have hstw : c.state ≠ .TimeWait := by
    rcases henv.state with e | e | e | e | e | e <;> rw [e] <;> intro h0 <;> cases h0
  rw [TcpLayerTopDataGeneralRowWith.arrive_open_with_open_spec iR iM eR eM c decoded seg bytes
    ce twOffers hstw (.inl (by
      change c.state ≠ .SynReceived
      rcases henv.state with e | e | e | e | e | e <;> rw [e] <;> exact conn.State.noConfusion))]
  have hif {α : Type} {q : Prop} [Decidable q] (u v : α) (hq : ¬ q) : (if q then u else v) = v := by
    simp [hq]
  refine (hif _ _ ?_).trans ?_
  · exact fun hh => Bool.false_ne_true (hsel.symm.trans hh)
  rw [h, arrive_open_general_of_env iR iM eR eM c x r seg bytes henv hsyn htxt h]

end

/-- `GoStep` for a row `arrive_open` ran on (`arrive_open_with` with no SACK
blocks taken and no CE mark honored): with the general path's ACK check
answering `Go`, the decision `.process` meets `RecvOk` and the processed row
meets `ProcOut`. -/
theorem open_go_step (hgo : (GoStep cookieKey))
    [noCookie : NoCookieKey cookieKey] :
    ∀ {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
      {config : memory.Config} {key : Std.Array U8 32#usize}
      {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
      {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
      {init : List (Inc Msg)} {inc : Inc Msg} {rs : ReceiveState}
      {net : Network} {bts : Bytes} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
      {netR : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded},
      TcpTopRel mem laws config key cookieKey s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey) →
      RowsInv mem laws config key cookieKey s cs l → NotBeforeInv mem laws s cs l → DueInv mem laws s cs l →
      SlotSome mem s at_ c →
      cs (slotRecordId at_ c) = init ++ [inc] →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc →
      OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs →
      c.now.val = (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).clock l now →
      Received net bts (.accept arv.segment) →
      fictionet_proto_tcp.segment.decode_received netR bytes = ok (.Ok decoded) →
      arrive.seg_of decoded (Slice.len bytes) = ok sg →
      bts = tcpOcts bytes.val →
      TcpSegmentRfc.Rep decoded.options arv.segment.options →
      (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false →
      (∀ x : Rx, x.arrival = arv → crossingSynAck inc.proto x = false) →
      rxVerd c arv.segment ≠ .rejectSendAck → rxVerd c arv.segment ≠ .dropMissingTs →
      arv.segment.header.flags.rst = false → arv.segment.header.flags.syn = false →
      arv.segment.header.flags.ack = true →
      SegRel sg arv.segment →
      arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c sg
        (Array.repeat 4#usize { left := 0#u32, right := 0#u32 }) 0#u8 = ok (.Go, c2) →
      arrive.Conn.arrive_open mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes = ok (arrive.Reply.None, c') →
      s'.clock.val = (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).clock l now →
      s'.reports_owed = (s.reports_owed || c'.reports.pending) →
      ∃ ceHon q samp m rest inc' urg,
        let x := openRx c c.now.val bts arv .process ceHon q samp
        RecvOk net (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto x ∧
        ProcOut mem laws config key cookieKey s' cs l ((tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).clock l now)
          at_ c c' init inc x m rest inc' urg := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  intro M Bf Rn Rw Ow mem laws config key s s' cs l h now at_ c c2 c' init inc rs net bts arv sg
    bytes netR decoded hrel hR hRows hNB hDue hslot hcs hmatch henv hnow hrecv hdec hsg hbts hrep0
    hsyn hcross hv1 hv2 hrst hsynf hackf hseg hack hopen hclk hrep
  unfold GoStep at hgo
  exact hgo (ce := false) hrel hR hRows hNB hDue hslot hcs hmatch henv hnow hrecv hdec hsg hbts
    hrep0 hsyn hcross (by intro h0; cases h0) hv1 hv2 hrst hsynf hackf hack
    (arrive_open_general_of_env _ _ _ _ c c' .None sg bytes henv (syn_acked_of_rows hRows hslot)
      hseg.text_le hopen) hclk hrep

/-- `GoStep` for `arrive_open`'s header-predicted branches: their own run gives
the general path's ACK check answering `Go`, and the reply `None`. -/
theorem open_go_step_predicted (hgo : (GoStep cookieKey))
    [noCookie : NoCookieKey cookieKey] :
    ∀ {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
      {config : memory.Config} {key : Std.Array U8 32#usize}
      {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
      {h : List LayerEv} {now : U64} {at_ : Usize} {c c' : conn.Conn Bf Rn}
      {init : List (Inc Msg)} {inc : Inc Msg} {rs : ReceiveState}
      {net : Network} {bts : Bytes} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
      {netR : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded},
      TcpTopRel mem laws config key cookieKey s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey) →
      RowsInv mem laws config key cookieKey s cs l → NotBeforeInv mem laws s cs l → DueInv mem laws s cs l →
      SlotSome mem s at_ c →
      cs (slotRecordId at_ c) = init ++ [inc] →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc →
      OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs →
      c.now.val = (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).clock l now →
      Received net bts (.accept arv.segment) →
      fictionet_proto_tcp.segment.decode_received netR bytes = ok (.Ok decoded) →
      arrive.seg_of decoded (Slice.len bytes) = ok sg →
      bts = tcpOcts bytes.val →
      TcpSegmentRfc.Rep decoded.options arv.segment.options →
      (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false →
      (∀ x : Rx, x.arrival = arv → crossingSynAck inc.proto x = false) →
      rxVerd c arv.segment ≠ .rejectSendAck → rxVerd c arv.segment ≠ .dropMissingTs →
      arv.segment.header.flags.rst = false → arv.segment.header.flags.syn = false →
      arv.segment.header.flags.ack = true →
      SegRel sg arv.segment →
      ((∃ w rm, PredData mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst c sg w rm) ∨
        (∃ ack, PredAck mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst c sg ack)) →
      ∀ r, arrive.Conn.arrive_open mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes = ok (r, c') →
      s'.clock.val = (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).clock l now →
      s'.reports_owed = (s.reports_owed || c'.reports.pending) →
      r = .None ∧ ∃ ceHon q samp m rest inc' urg,
        let x := openRx c c.now.val bts arv .process ceHon q samp
        RecvOk net (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto x ∧
        ProcOut mem laws config key cookieKey s' cs l ((tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).clock l now)
          at_ c c' init inc x m rest inc' urg := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  intro M Bf Rn Rw Ow mem laws config key s s' cs l h now at_ c c' init inc rs net bts arv sg
    bytes netR decoded hrel hR hRows hNB hDue hslot hcs hmatch henv hnow hrecv hdec hsg hbts hrep0
    hsyn hcross hv1 hv2 hrst hsynf hackf hseg hp r hopen hclk hrep
  obtain ⟨hr, c2, hack⟩ := arrive_open_predicted_go _ _ _ _ c c' r sg bytes henv
    (syn_acked_of_rows hRows hslot) hseg.text_le hp hopen
  subst hr
  exact ⟨rfl, open_go_step hgo hrel hR hRows hNB hDue hslot hcs hmatch henv hnow hrecv hdec hsg hbts
    hrep0 hsyn hcross hv1 hv2 hrst hsynf hackf hseg hack hopen hclk hrep⟩

end TcpLayerTopDataGeneralPredictedStep

#print axioms TcpLayerTopDataGeneralPredictedStep.route_plain
#print axioms TcpLayerTopDataGeneralPredictedStep.open_go_step_predicted
#print axioms TcpLayerTopDataGeneralPredicted.arrive_open_predicted_ack_eq_general
#print axioms TcpLayerTopDataGeneralPredicted.arrive_open_predicted_data_eq_general
