import FictionetLayerTcp
import TcpSerialEquivalence
import TcpSegment
import StorageLaws
import TcpProtoSpec.Cubic
import FictionetInterfaceDatagrams.Groups.DatagramSharedASliceU8_addresses
import LayerRfc
import AddressOctets
import RfcFormTcpHost
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import RttProofs
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Effect.Tcp.TakeGeneral
import TcpLayer.Effect.Tcp.TakeGeneralLooked
import TcpLayer.Effect.Tcp.TimeWaitHandoff
import TcpLayer.Lemmas.Data.Take.Predicted.Decode
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Arrive.RecoveryAckedFrame
import TcpLayer.Lemmas.Calls.FindEstablishedEnds
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Dispatch.MatchesPeer
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Dispatch.FindDispatchRfc
import TcpLayer.Lemmas.Host.SendOfOwedOk
import TcpLayer.Effect.Tcp.OwedWireLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Effect.Tcp.Constants
import TcpLayer.Lemmas.Cookie.OverflowUntaken
import TcpLayer.Lemmas.Handshake.Cookie.Path2.AtRowAfterConfirm
import TcpLayer.Effect.Tcp.TakeUnfiled
import TcpLayer.Effect.Tcp.TakePredicted
import TcpLayer.Effect.Tcp.TakePredictedStateAckDeclined
import TcpLayer.Lemmas.Calls.TakePredictedStateAckSome
import TcpLayer.Effect.Tcp.Take

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option quotPrecheck false

namespace TcpLayerCalls

open TcpLayerArrive (bind_ok_inv ok_inj)
open TcpLayerAcceptable (ok_of_spec)

local notation "⟪" l "⟫" => List.map (fun b : U8 => UInt8.ofNat (UScalar.val b)) l

local notation "net⟦" n "⟧" => (match (generalizing := false) n with
  | fictionet_proto_tcp.segment.Network.V4 s d =>
    TcpProtoSpec.Network.ipv4 (UScalar.bv s) (UScalar.bv d)
  | fictionet_proto_tcp.segment.Network.V6 s d =>
    TcpProtoSpec.Network.ipv6 (UScalar.bv s) (UScalar.bv d))

local notation "RFCERR " e:max => (match e with
  | user.CallError.ConnectionDoesNotExist => TcpProtoSpec.CallError.connectionDoesNotExist
  | user.CallError.ConnectionClosing => TcpProtoSpec.CallError.connectionClosing
  | user.CallError.ConnectionAlreadyExists => TcpProtoSpec.CallError.connectionAlreadyExists
  | user.CallError.RemoteSocketUnspecified => TcpProtoSpec.CallError.remoteSocketUnspecified
  | user.CallError.InvalidRemote => TcpProtoSpec.CallError.invalidRemote
  | user.CallError.InsufficientResources => TcpProtoSpec.CallError.insufficientResources
  | user.CallError.PortInUse => TcpProtoSpec.CallError.connectionAlreadyExists)

local notation "LIVE " a:max tr:max =>
  TcpProtoSpec.connectionLive a tr = true

local notation "endsPair " e:max =>
  ({ localSocket :=
       { address := match conn.Ends.network e with
           | fictionet_proto_tcp.segment.Network.V4 s _ => AddressesRoutes.Address.v4 (UScalar.bv s)
           | fictionet_proto_tcp.segment.Network.V6 s _ => AddressesRoutes.Address.v6 (UScalar.bv s),
         port := UInt16.ofNat (UScalar.val (conn.Ends.local_port e)) },
     remoteSocket :=
       { address := match conn.Ends.network e with
           | fictionet_proto_tcp.segment.Network.V4 _ d => AddressesRoutes.Address.v4 (UScalar.bv d)
           | fictionet_proto_tcp.segment.Network.V6 _ d => AddressesRoutes.Address.v6 (UScalar.bv d),
         port := UInt16.ofNat (UScalar.val (conn.Ends.remote_port e)) } } :
    TcpProtoSpec.Lookup.Pair AddressesRoutes.Address)

local notation "inPair(" n ", " seg ")" =>
  ({ localSocket :=
       { address := match (generalizing := false) n with
           | fictionet_proto_tcp.segment.Network.V4 _ d => AddressesRoutes.Address.v4 (UScalar.bv d)
           | fictionet_proto_tcp.segment.Network.V6 _ d => AddressesRoutes.Address.v6 (UScalar.bv d),
         port := (TcpProtoSpec.Segment.header seg).dstPort },
     remoteSocket :=
       { address := match (generalizing := false) n with
           | fictionet_proto_tcp.segment.Network.V4 s _ => AddressesRoutes.Address.v4 (UScalar.bv s)
           | fictionet_proto_tcp.segment.Network.V6 s _ => AddressesRoutes.Address.v6 (UScalar.bv s),
         port := (TcpProtoSpec.Segment.header seg).srcPort } } :
    TcpProtoSpec.Lookup.Pair AddressesRoutes.Address)

local notation "rowAwaits " r:max =>
  ({ address := match conn.Conn.bound r with
       | conn.Bound.Any => none
       | conn.Bound.V4 a => some (AddressesRoutes.Address.v4 (UScalar.bv a))
       | conn.Bound.V6 a => some (AddressesRoutes.Address.v6 (UScalar.bv a)),
     port := UInt16.ofNat (UScalar.val (conn.Ends.local_port (conn.Incarnation.ends (conn.Conn.incarnation r)))),
     remote := none } : TcpProtoSpec.Lookup.Awaits AddressesRoutes.Address)

local notation "rowsRecords " rs:max =>
  ({ tcbs := List.filterMap (fun o => match o with
       | some r => match conn.Incarnation.state (conn.Conn.incarnation r) with
         | conn.State.Closed | conn.State.Listen => none
         | _ => some (endsPair (conn.Incarnation.ends (conn.Conn.incarnation r)))
       | none => none) rs,
     listening := List.filterMap (fun o => match o with
       | some r => match conn.Incarnation.state (conn.Conn.incarnation r) with
         | conn.State.Listen => some (rowAwaits r)
         | _ => none
       | none => none) rs } : TcpProtoSpec.Lookup.Records AddressesRoutes.Address)

local notation "inArrival(" d ", " n ", " seg ")" =>
  ({ segment := seg,
     broadcastDestination :=
       (fictionet_interface_datagrams.Datagram.directed_broadcast d ||
       (match (generalizing := false) fictionet_interface_datagrams.Datagram.link d with
        | .Unicast => false
        | _ => true)) ||
       TcpProtoSpec.Network.localGroup (match (generalizing := false) n with
         | fictionet_proto_tcp.segment.Network.V4 src dst =>
           TcpProtoSpec.Network.ipv4 (UScalar.bv dst) (UScalar.bv src)
         | fictionet_proto_tcp.segment.Network.V6 src dst =>
           TcpProtoSpec.Network.ipv6 (UScalar.bv dst) (UScalar.bv src)),
     sourceValid :=
       !fictionet_interface_datagrams.Datagram.source_directed_broadcast d &&
       !fictionet_interface_datagrams.Datagram.source_anycast d &&
       !(TcpProtoSpec.Network.remoteGroup (match (generalizing := false) n with
         | fictionet_proto_tcp.segment.Network.V4 src dst =>
           TcpProtoSpec.Network.ipv4 (UScalar.bv dst) (UScalar.bv src)
         | fictionet_proto_tcp.segment.Network.V6 src dst =>
           TcpProtoSpec.Network.ipv6 (UScalar.bv dst) (UScalar.bv src))),
     sourceUnspecified := TcpProtoSpec.unspecifiedSource (match (generalizing := false) n with
       | fictionet_proto_tcp.segment.Network.V4 src _ => AddressesRoutes.Address.v4 src.bv
       | fictionet_proto_tcp.segment.Network.V6 src _ => AddressesRoutes.Address.v6 src.bv) } :
    TcpProtoSpec.Arrival)

/-! # Host-level ingress dispatch and egress reset pipeline against `rfc/tcp`

Composes the per-function TCP proofs (`TcpLayerUser`, `TcpLayerHost`,
`TcpLayerDispatch`, `TcpSegmentRfc`, `TcpLayerQueue`) over the whole host `Tcp`:

* `take_dispatch_rfc`: the whole-host ingress `Tcp.take` composes queue
  backpressure (`Untaken`), wire decoding (`Received ... (.drop e)`),
  MUST-57/63 SYN discard (`Lookup.Dispatch ... .ignored`), and TCB / listener /
  CLOSED lookup (`Lookup.Dispatch`).
* `prepare_emit_reset_rfc`: the `Layer` trait's `wake`, `prepare`, and `emit`
  on a host with a queued reset wake immediately (`0#u64`), prepare a 20-byte
  TCP datagram (`protocol = 6`), and emit an encoded segment meeting
  `TcpProtoSpec.RstFormOk` (RFC 9293 §3.5.2). -/

/-! ## Notations into `rfc/tcp` (no package definitions in statements) -/

/-- The destination admission shared by the ordinary and predicted receive paths. -/
def UnicastDestination (d : fictionet_interface_datagrams.Datagram (Slice U8))
    (network : fictionet_proto_tcp.segment.Network) : Prop :=
  (d.directed_broadcast ||
    (match d.link with | .Unicast => false | _ => true) ||
    (match network with
      | .V4 src dst => TcpProtoSpec.Network.ipv4 dst.bv src.bv
      | .V6 src dst => TcpProtoSpec.Network.ipv6 dst.bv src.bv).localGroup) = false

private theorem ingress_of_unicast (d : fictionet_interface_datagrams.Datagram (Slice U8))
    (network : fictionet_proto_tcp.segment.Network) (seg : TcpProtoSpec.Segment)
    (admitted : UnicastDestination d network) :
    TcpProtoSpec.Lookup.discardsIngress inArrival(d, network, seg) =
      TcpProtoSpec.discardsSyn inArrival(d, network, seg) := by
  unfold TcpProtoSpec.Lookup.discardsIngress TcpProtoSpec.discardsBroadcast
  have hg : (inArrival(d, network, seg)).broadcastDestination = false := admitted
  rw [hg, Bool.false_or]

variable {M Bf Rn Rw Ow : Type}

theorem decode_received_rfc_detailed (network : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (r : core.result.Result fictionet_proto_tcp.segment.Decoded fictionet_proto_tcp.segment.DecodeError)
    (hdec : fictionet_proto_tcp.segment.decode_received network bytes = ok r) :
    match r with
    | .Err e => TcpProtoSpec.Received net⟦network⟧ ⟪bytes.val⟫ (.drop (TcpSegmentRfc.errOf e))
    | .Ok d =>
        ∃ seg, TcpProtoSpec.Received net⟦network⟧ ⟪bytes.val⟫ (.accept seg) ∧
          seg.header = {
            srcPort := UInt16.ofNat d.fields.source_port.val,
            dstPort := UInt16.ofNat d.fields.destination_port.val,
            seq := UInt32.ofNat d.fields.sequence.val,
            ack := UInt32.ofNat d.fields.acknowledgment.val,
            dataOffset := d.fields.data_offset.val,
            reserved := d.fields.reserved.val,
            flags := TcpProtoSpec.Flags.ofNat d.fields.flags.val,
            window := UInt16.ofNat d.fields.window.val,
            checksum := UInt16.ofNat d.fields.checksum.val,
            urgent := UInt16.ofNat d.fields.urgent.val } ∧
          TcpSegmentRfc.Rep d.options seg.options := by
  have hnet_eq : TcpSegmentRfc.netOf network = net⟦network⟧ := by cases network <;> rfl
  have htb_eq : TcpSegmentRfc.tb bytes.val = ⟪bytes.val⟫ := rfl
  have hlen_tb : ⟪bytes.val⟫.length = bytes.length := by simp [Slice.length]
  unfold fictionet_proto_tcp.segment.decode_received at hdec
  by_cases h20 : Slice.len bytes < fictionet_proto_tcp.segment.FIXED_LEN
  · simp only [h20, ↓reduceIte, ok.injEq] at hdec; subst hdec
    have hlt20 : ⟪bytes.val⟫.length < TcpProtoSpec.fixedHeaderLen := by
      simp only [TcpProtoSpec.fixedHeaderLen, hlen_tb]
      have : bytes.length < 20 := by simpa [fictionet_proto_tcp.segment.FIXED_LEN, Slice.len_val] using h20
      omega
    exact hlt20
  · simp only [h20, ↓reduceIte] at hdec
    have hge20 : 20 ≤ bytes.length := by
      have : ¬ bytes.length < 20 := by simpa [fictionet_proto_tcp.segment.FIXED_LEN, Slice.len_val] using h20
      omega
    have hge20_tb : TcpProtoSpec.fixedHeaderLen ≤ ⟪bytes.val⟫.length := by
      simp only [TcpProtoSpec.fixedHeaderLen, hlen_tb]; omega
    obtain ⟨m, hm, hmv⟩ : ∃ m, fictionet_proto_tcp.segment.max_segment_len network = ok m ∧
        m.val = TcpProtoSpec.maxSegmentLen net⟦network⟧ := by
      cases network <;> exact ⟨_, rfl, by simp [TcpProtoSpec.maxSegmentLen]⟩
    rw [hm, bind_ok] at hdec
    by_cases hmax : m < Slice.len bytes
    · simp only [hmax, ↓reduceIte, ok.injEq] at hdec; subst hdec
      have hgt : TcpProtoSpec.maxSegmentLen net⟦network⟧ < ⟪bytes.val⟫.length := by
        have : m.val < bytes.length := by simpa [Slice.len_val] using hmax
        omega
      exact hgt
    · simp only [hmax, ↓reduceIte] at hdec
      have hle_max : bytes.length ≤ TcpProtoSpec.maxSegmentLen (TcpSegmentRfc.netOf network) := by
        have : ¬ m.val < bytes.length := by simpa [Slice.len_val] using hmax
        rw [hnet_eq]; omega
      obtain ⟨b12, hb12, hdec⟩ := bind_ok_inv hdec
      obtain ⟨doff, hdoff, hdec⟩ := bind_ok_inv hdec
      have hb12_eq : bytes.val[12]! = b12 := by
        have h12 : (12#usize).val < bytes.length := by show 12 < bytes.length; omega
        have h12v : 12 < bytes.val.length := by
          have : bytes.val.length = bytes.length := rfl; omega
        obtain ⟨x, hx, hxv⟩ := ok_of_spec (Slice.index_usize_spec bytes 12#usize h12)
        rw [hb12] at hx; rw [ok_inj hx, hxv]
        simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h12v]
      have hdoff_v : doff.val = (TcpProtoSpec.parseHeader ⟪bytes.val⟫).dataOffset := by
        obtain ⟨z, hz, hzv, -⟩ := ok_of_spec (UScalar.ShiftRight_IScalar_spec b12 4#i32 (by decide) (by decide))
        rw [hdoff] at hz; rw [ok_inj hz]
        have hsr : z.val = b12.val / 16 := by simpa [Nat.shiftRight_eq_div_pow] using hzv
        have hba : TcpProtoSpec.byteAt ⟪bytes.val⟫ 12 = b12.val := by
          rw [← htb_eq, TcpSegmentRfc.byteAt_tb _ _ (by show 12 < bytes.length; omega), hb12_eq]
        simpa [TcpProtoSpec.parseHeader, hba] using hsr
      by_cases hdo5 : doff < 5#u8
      · simp only [hdo5, ↓reduceIte, ok.injEq] at hdec; subst hdec
        have hlt5 : (TcpProtoSpec.parseHeader ⟪bytes.val⟫).dataOffset < 5 := by
          have : doff.val < 5 := hdo5
          omega
        exact ⟨hge20_tb, hlt5⟩
      · simp only [hdo5, ↓reduceIte] at hdec
        have hge5 : 5 ≤ (TcpProtoSpec.parseHeader ⟪bytes.val⟫).dataOffset := by
          have : ¬ doff.val < 5 := hdo5
          omega
        simp only [lift, bind_ok] at hdec
        obtain ⟨hl, hhl, hdec⟩ := bind_ok_inv hdec
        have hhl_v : hl.val = 4 * (TcpProtoSpec.parseHeader ⟪bytes.val⟫).dataOffset := by
          have hmul := TcpLayerArrive.mul_ok _ _ _ hhl
          have hcast : (UScalar.cast .Usize doff).val = doff.val := by
            rw [UScalar.cast_val_eq]
            have hb : doff.val < 256 := doff.hBounds
            have hpow : 256 ≤ 2 ^ UScalarTy.Usize.numBits := by
              rcases System.Platform.numBits_eq with e | e <;> simp [UScalarTy.numBits, e]
            exact Nat.mod_eq_of_lt (by omega)
          have h4v : (4#usize).val = 4 := rfl
          rw [h4v, hcast] at hmul
          omega
        by_cases hbey : Slice.len bytes < hl
        · simp only [hbey, ↓reduceIte, ok.injEq] at hdec; subst hdec
          have hlt_hl : ⟪bytes.val⟫.length < 4 * (TcpProtoSpec.parseHeader ⟪bytes.val⟫).dataOffset := by
            have : bytes.length < hl.val := by simpa [Slice.len_val] using hbey
            omega
          exact ⟨hge20_tb, hlt_hl⟩
        · simp only [hbey, ↓reduceIte] at hdec
          have hge_hl : 4 * (TcpProtoSpec.parseHeader ⟪bytes.val⟫).dataOffset ≤ ⟪bytes.val⟫.length := by
            have : ¬ bytes.length < hl.val := by simpa [Slice.len_val] using hbey
            omega
          obtain ⟨ck, hck, hck_eq⟩ := TcpSegmentRfc.ok_of_spec (TcpSegmentRfc.checksum_ok_spec network bytes hge20 hle_max)
          rw [hck, bind_ok] at hdec
          cases ck with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at hdec; subst hdec
            have hckf : TcpProtoSpec.checksumOk net⟦network⟧ ⟪bytes.val⟫ = false := by
              rw [← hnet_eq, ← htb_eq]; exact hck_eq.symm
            exact ⟨hge20_tb, hckf⟩
          | true =>
            simp only [↓reduceIte] at hdec
            obtain ⟨flds, hflds, hfok⟩ := TcpSegmentRfc.ok_of_spec (TcpSegmentRfc.fields_spec bytes hge20)
            rw [hflds, bind_ok] at hdec
            have fixedLen : fictionet_proto_tcp.segment.FIXED_LEN.val = TcpProtoSpec.fixedHeaderLen := by
              simp [fictionet_proto_tcp.segment.FIXED_LEN, TcpProtoSpec.fixedHeaderLen]
            have headerLen : hl.val = TcpProtoSpec.headerLen ⟪bytes.val⟫ := hhl_v
            have endLe : hl.val ≤ bytes.length := by
              rw [hhl_v, ← hlen_tb]
              exact hge_hl
            obtain ⟨area, areaOk, areaSlice, areaLength⟩ := ok_of_spec
              (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
                { start := fictionet_proto_tcp.segment.FIXED_LEN, «end» := hl } bytes
                (by
                  change fictionet_proto_tcp.segment.FIXED_LEN.val ≤ hl.val
                  rw [fixedLen, hhl_v]
                  unfold TcpProtoSpec.fixedHeaderLen
                  omega) endLe)
            have offsetLe : (TcpProtoSpec.parseHeader ⟪bytes.val⟫).dataOffset ≤ 15 := by
              change TcpProtoSpec.byteAt ⟪bytes.val⟫ 12 / 16 ≤ 15
              unfold TcpProtoSpec.byteAt
              have byteBound := UInt8.toNat_lt (⟪bytes.val⟫.getD 12 0)
              omega
            have areaFits : area.length ≤ 40 := by
              change area.length = hl.val - fictionet_proto_tcp.segment.FIXED_LEN.val at areaLength
              rw [areaLength, fixedLen, hhl_v]
              unfold TcpProtoSpec.fixedHeaderLen
              omega
            obtain ⟨opts, optsOk, os, tolerated, represented⟩ :=
              ok_of_spec (TcpSegmentRfc.options_received_spec area areaFits)
            have areaExact : TcpSegmentRfc.tb area.val = TcpProtoSpec.optionArea ⟪bytes.val⟫ := by
              rw [areaSlice, List.slice, TcpSegmentRfc.tb_take, TcpSegmentRfc.tb_drop,
                TcpProtoSpec.optionArea, ← headerLen, ← htb_eq]
              change ((TcpSegmentRfc.tb bytes.val).drop fictionet_proto_tcp.segment.FIXED_LEN.val).take
                (hl.val - fictionet_proto_tcp.segment.FIXED_LEN.val) = _
              rw [fixedLen]
            rw [areaExact] at tolerated
            rw [Slice.index_SliceIndexRangeUsizeSliceInst, areaOk, bind_ok, optsOk, bind_ok] at hdec
            obtain rfl := ok_inj hdec
            have hckt : TcpProtoSpec.checksumOk net⟦network⟧ ⟪bytes.val⟫ = true := by
              rw [← hnet_eq, ← htb_eq]; exact hck_eq.symm
            refine ⟨{ header := TcpProtoSpec.parseHeader ⟪bytes.val⟫, options := os,
                      data := TcpProtoSpec.payload ⟪bytes.val⟫ }, ?_, ?_, represented⟩
            · refine ⟨by simp [TcpProtoSpec.fixedHeaderLen, hlen_tb]; omega,
                by rw [← hnet_eq, hlen_tb]; exact hle_max,
                hge5, hge_hl, hckt, rfl, rfl, tolerated⟩
            · simp only [TcpProtoSpec.parseHeader, ← htb_eq]
              rw [← hfok.src, ← hfok.dst, ← hfok.seq, ← hfok.ack, ← hfok.off,
                  ← hfok.res, ← hfok.flags, ← hfok.win, ← hfok.sum, ← hfok.urg]

theorem decode_received_rfc_with_options (network : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (r : core.result.Result fictionet_proto_tcp.segment.Decoded fictionet_proto_tcp.segment.DecodeError)
    (hdec : fictionet_proto_tcp.segment.decode_received network bytes = ok r) :
    match r with
    | .Err _ => ∃ e, TcpProtoSpec.Received net⟦network⟧ ⟪bytes.val⟫ (.drop e)
    | .Ok d =>
        ∃ seg, TcpProtoSpec.Received net⟦network⟧ ⟪bytes.val⟫ (.accept seg) ∧
          seg.header = {
            srcPort := UInt16.ofNat d.fields.source_port.val,
            dstPort := UInt16.ofNat d.fields.destination_port.val,
            seq := UInt32.ofNat d.fields.sequence.val,
            ack := UInt32.ofNat d.fields.acknowledgment.val,
            dataOffset := d.fields.data_offset.val,
            reserved := d.fields.reserved.val,
            flags := TcpProtoSpec.Flags.ofNat d.fields.flags.val,
            window := UInt16.ofNat d.fields.window.val,
            checksum := UInt16.ofNat d.fields.checksum.val,
            urgent := UInt16.ofNat d.fields.urgent.val } ∧
          TcpSegmentRfc.Rep d.options seg.options := by
  cases r with
  | Ok d => exact decode_received_rfc_detailed network bytes (.Ok d) hdec
  | Err e => exact ⟨TcpSegmentRfc.errOf e, decode_received_rfc_detailed network bytes (.Err e) hdec⟩

theorem decode_received_total_rfc (network : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) :
    ∃ r, fictionet_proto_tcp.segment.decode_received network bytes = ok r ∧
      match r with
      | .Err _ => ∃ e, TcpProtoSpec.Received net⟦network⟧ ⟪bytes.val⟫ (.drop e)
      | .Ok d =>
          ∃ seg, TcpProtoSpec.Received net⟦network⟧ ⟪bytes.val⟫ (.accept seg) ∧
            seg.header = {
              srcPort := UInt16.ofNat d.fields.source_port.val,
              dstPort := UInt16.ofNat d.fields.destination_port.val,
              seq := UInt32.ofNat d.fields.sequence.val,
              ack := UInt32.ofNat d.fields.acknowledgment.val,
              dataOffset := d.fields.data_offset.val,
              reserved := d.fields.reserved.val,
              flags := TcpProtoSpec.Flags.ofNat d.fields.flags.val,
              window := UInt16.ofNat d.fields.window.val,
              checksum := UInt16.ofNat d.fields.checksum.val,
              urgent := UInt16.ofNat d.fields.urgent.val } ∧
            seg.data = ⟪bytes.val.drop (4 * d.fields.data_offset.val)⟫ := by
  have hnet_eq : TcpSegmentRfc.netOf network = net⟦network⟧ := by cases network <;> rfl
  have htot : ∃ r, fictionet_proto_tcp.segment.decode_received network bytes = ok r := by
    unfold fictionet_proto_tcp.segment.decode_received
    by_cases h20 : Slice.len bytes < fictionet_proto_tcp.segment.FIXED_LEN
    · simp only [h20, ↓reduceIte]; exact ⟨_, rfl⟩
    · simp only [h20, ↓reduceIte]
      have hge20 : 20 ≤ bytes.length := by
        have : ¬ bytes.length < 20 := by simpa [fictionet_proto_tcp.segment.FIXED_LEN, Slice.len_val] using h20
        omega
      obtain ⟨m, hm, hmv⟩ : ∃ m, fictionet_proto_tcp.segment.max_segment_len network = ok m ∧
          m.val = TcpProtoSpec.maxSegmentLen net⟦network⟧ := by
        cases network <;> exact ⟨_, rfl, by simp [TcpProtoSpec.maxSegmentLen]⟩
      rw [hm, bind_ok]
      by_cases hmax : m < Slice.len bytes
      · simp only [hmax, ↓reduceIte]; exact ⟨_, rfl⟩
      · simp only [hmax, ↓reduceIte]
        have hle_max : bytes.length ≤ TcpProtoSpec.maxSegmentLen (TcpSegmentRfc.netOf network) := by
          have : ¬ m.val < bytes.length := by simpa [Slice.len_val] using hmax
          rw [hnet_eq]; omega
        obtain ⟨b12, hb12, -⟩ := ok_of_spec (Slice.index_usize_spec bytes 12#usize (by show 12 < bytes.length; omega))
        obtain ⟨doff, hdoff, hdoffv, -⟩ := ok_of_spec (UScalar.ShiftRight_IScalar_spec b12 4#i32 (by decide) (by decide))
        rw [hb12, bind_ok, hdoff, bind_ok]
        by_cases hdo5 : doff < 5#u8
        · simp only [hdo5, ↓reduceIte]; exact ⟨_, rfl⟩
        · simp only [hdo5, ↓reduceIte, lift, bind_ok]
          have hdo_le15 : doff.val ≤ 15 := by
            have hb : b12.val < 256 := b12.hBounds
            have : doff.val = b12.val / 16 := by simpa [Nat.shiftRight_eq_div_pow] using hdoffv
            omega
          have hcast : (UScalar.cast .Usize doff).val = doff.val := by
            rw [UScalar.cast_val_eq]
            have hpow : 256 ≤ 2 ^ UScalarTy.Usize.numBits := by
              rcases System.Platform.numBits_eq with e | e <;> simp [UScalarTy.numBits, e]
            exact Nat.mod_eq_of_lt (by omega)
          have h60m : 60 ≤ UScalar.max .Usize := by
            simp [UScalar.max, UScalarTy.numBits]; rcases System.Platform.numBits_eq with e | e <;> simp [e]
          obtain ⟨hl, hhl, hhlv⟩ := ok_of_spec (UScalar.mul_spec (x := 4#usize) (y := UScalar.cast .Usize doff)
            (by simp [hcast]; omega))
          have hhl_nat : hl.val = 4 * doff.val := by
            have h4 : (4#usize).val = 4 := rfl
            rw [hhlv, h4, hcast]
          rw [hhl, bind_ok]
          by_cases hbey : Slice.len bytes < hl
          · simp only [hbey, ↓reduceIte]; exact ⟨_, rfl⟩
          · simp only [hbey, ↓reduceIte]
            have hge_hl : hl.val ≤ bytes.length := by
              have : ¬ bytes.length < hl.val := by simpa [Slice.len_val] using hbey
              omega
            obtain ⟨ck, hck, -⟩ := ok_of_spec (TcpSegmentRfc.checksum_ok_spec network bytes hge20 hle_max)
            rw [hck, bind_ok]
            cases ck with
            | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨_, rfl⟩
            | true =>
              simp only [↓reduceIte]
              obtain ⟨flds, hflds, -⟩ := ok_of_spec (TcpSegmentRfc.fields_spec bytes hge20)
              rw [hflds, bind_ok]
              have hdo_ge5 : 5 ≤ doff.val := by have : ¬ doff.val < 5 := hdo5; omega
              have hfix20 : (fictionet_proto_tcp.segment.FIXED_LEN : Usize).val = 20 := by
                simp [fictionet_proto_tcp.segment.FIXED_LEN]
              have h20_le_hl : (fictionet_proto_tcp.segment.FIXED_LEN : Usize).val ≤ hl.val := by omega
              obtain ⟨s_opt, hs_opt, -, hs_opt_len⟩ := ok_of_spec
                (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
                  { start := fictionet_proto_tcp.segment.FIXED_LEN, «end» := hl } bytes h20_le_hl hge_hl)
              rw [Slice.index_SliceIndexRangeUsizeSliceInst, hs_opt, bind_ok]
              have h40 : s_opt.length ≤ 40 := by
                have hlen_eq : s_opt.length = hl.val - (fictionet_proto_tcp.segment.FIXED_LEN : Usize).val := hs_opt_len
                omega
              obtain ⟨opts, hopts, -, -, -⟩ := ok_of_spec (TcpSegmentRfc.options_received_spec s_opt h40)
              rw [hopts, bind_ok]
              exact ⟨_, rfl⟩
  obtain ⟨r, hr⟩ := htot
  refine ⟨r, hr, ?_⟩
  have hcl := decode_received_rfc_with_options network bytes r hr
  cases r with
  | Err _ => exact hcl
  | Ok d =>
    obtain ⟨seg, hrec, hhdr, -⟩ := hcl
    refine ⟨seg, hrec, hhdr, ?_⟩
    have hdata := hrec.2.2.2.2.2.2.1
    have hdo : (TcpProtoSpec.parseHeader ⟪bytes.val⟫).dataOffset = d.fields.data_offset.val := by
      have := congrArg TcpProtoSpec.Header.dataOffset hrec.2.2.2.2.2.1
      rw [hhdr] at this; exact this.symm
    simp only [TcpProtoSpec.parseHeader] at hdo
    rw [hdata]
    simp only [TcpProtoSpec.payload, TcpProtoSpec.headerLen, hdo, List.map_drop]

private theorem syn_ignored_clean (dgram : fictionet_interface_datagrams.Datagram (Slice U8))
    (network : fictionet_proto_tcp.segment.Network) (f : U8) (seg : TcpProtoSpec.Segment)
    (hf : seg.header.flags = TcpProtoSpec.Flags.ofNat f.val) :
    ∃ syns, syns_of dgram = ok syns ∧
      syn_ignored f syns network = ok (TcpProtoSpec.discardsSyn inArrival(dgram, network, seg)) := by
  cases network with
  | V4 ns nd => exact TcpLayerHost.syn_ignored_rfc dgram (.V4 ns nd) f seg hf
  | V6 ns nd => exact TcpLayerHost.syn_ignored_rfc dgram (.V6 ns nd) f seg hf

local notation "dispatchAt(" rs ", " pair ", " arr ", " idx ")" =>
  ((idx : Usize).val < List.length rs ∧ ∃ row, rs[(idx : Usize).val]? = some (some row) ∧
    ((row.incarnation.state ≠ .Closed ∧ row.incarnation.state ≠ .Listen ∧
        TcpProtoSpec.Lookup.Dispatch (rowsRecords rs) pair arr (.tcb pair)) ∨
     (row.incarnation.state = .Listen ∧
        TcpProtoSpec.Lookup.Dispatch (rowsRecords rs) pair arr (.listen (rowAwaits row)))))

local notation "cookieUntaken(" mem ", " lw ", " s ", " s' ", " sClk ", " rs ", " eff ")" =>
  (∃ t : Tcp _ _ _ _ _, (t = sClk ∨ ∃ idx0 : Usize, idx0.val < List.length rs ∧
      Tcp.tick_row_for_take mem sClk idx0 eff = ok (true, t)) ∧
    s' = { t with owed := Tcp.owed s' } ∧
    PoolProofs.Lawful.view lw (Tcp.owed s') = PoolProofs.Lawful.view lw (Tcp.owed s) ∧
    Slice.length (PoolProofs.Lawful.view lw (Tcp.owed s)) ≤ UScalar.val (Tcp.owed_len s))

local notation "handoffTo(" mem ", " s ", " rs ", " network ", " bytes ", " now
    ", " pair ", " arr ", " idx ")" =>
  (∃ origin : Usize, ∃ afterTick decoded segment offers,
    dispatchAt(rs, pair, arr, origin) ∧
    fictionet_proto_tcp.segment.decode_received network bytes = ok (.Ok decoded) ∧
    arrive.seg_of decoded (Slice.len bytes) = ok segment ∧
    Tcp.find_for mem s network decoded.fields.source_port
      decoded.fields.destination_port = ok (some origin) ∧
    Tcp.tick_row_for_take mem s origin now = ok (false, afterTick) ∧
    Tcp.time_wait_handoff mem afterTick origin network decoded.fields.source_port
      decoded.fields.destination_port segment decoded.options.mss 0#u32 =
        ok (offers, some idx))

private theorem take_general_dispatch_core {mem : memory.Memory M Bf Rn Rw Ow}
    (lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_OwedSliceOwedInst
      mem.coreconvertAsMutSelf_OwedSliceOwedInst)
    (rowsLawful : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (bufLawful : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst)
    (s s' : Tcp M Bf Rn Rw Ow) (rs : List (Option (conn.Conn Bf Rn))) (count : Usize)
    (dgram : fictionet_interface_datagrams.Datagram (Slice U8))
    (network : fictionet_proto_tcp.segment.Network) (specNet : TcpProtoSpec.Network)
    (bytes : Slice U8) (syns : Syns) (ce : Bool) (now : U64) (arrived : Arrived)
    (hsn : specNet = net⟦network⟧)
    (hcnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count)
    (hlen : count.val = rs.length)
    (hrow : ∀ i : Usize, i.val < rs.length →
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok (rs[i.val]?.join))
    (admitted : UnicastDestination dgram network)
    (hsyns : syns_of dgram = ok syns)
    (htake : Tcp.take_general mem s network bytes syns ce now = ok (arrived, s')) :
    let sClk := TcpLayerStepClock.stepped s now
    (∃ e, arrived = .Dropped ∧ s' = sClk ∧ TcpProtoSpec.Received specNet ⟪bytes.val⟫ (.drop e)) ∨
    (∃ seg, TcpProtoSpec.Received specNet ⟪bytes.val⟫ (.accept seg) ∧
        let arr := inArrival(dgram, network, seg)
        let pair := inPair(network, seg)
        (TcpProtoSpec.discardsSyn arr = true →
          arrived = .Ignored ∧ s' = sClk ∧
          TcpProtoSpec.Lookup.Dispatch (rowsRecords rs) pair arr .ignored) ∧
        (TcpProtoSpec.discardsSyn arr = false →
          (arrived = .Untaken →
            ((s' = sClk ∨ ∃ idx0 b_exp, idx0.val < rs.length ∧
              Tcp.tick_row_for_take mem sClk idx0 (TcpLayerStepClock.effNow s now) = ok (b_exp, s')) ∧
              s.owed_len.val = (lw.view s.owed).length) ∨
            cookieUntaken(mem, lw, s, s', sClk, rs, TcpLayerStepClock.effNow s now)) ∧
          (arrived = .Closed →
            (∀ reply, TcpProtoSpec.ClosedOk arr reply →
              TcpProtoSpec.Lookup.Dispatch (rowsRecords rs) pair arr (.closed reply)) ∨
            (∃ idx0 s1, idx0.val < rs.length ∧
              Tcp.tick_row_for_take mem sClk idx0 (TcpLayerStepClock.effNow s now) = ok (true, s1))) ∧
          (∀ idx, arrived = .Row idx →
            dispatchAt(rs, pair, arr, idx) ∨
            (∃ idx0 s1, idx0.val < rs.length ∧
              Tcp.tick_row_for_take mem sClk idx0 (TcpLayerStepClock.effNow s now) = ok (true, s1)) ∨
            handoffTo(mem, sClk, rs, network, bytes, TcpLayerStepClock.effNow s now, pair, arr, idx)))) := by
  let sClk : Tcp M Bf Rn Rw Ow := TcpLayerStepClock.stepped s now
  have hsClk_rows : sClk.rows = s.rows := by simp only [sClk, TcpLayerStepClock.stepped_eq]
  have hsClk_eta : { sClk with rows := s.rows } = sClk := by rw [← hsClk_rows]
  have hsClk_owed : sClk.owed = s.owed := by simp only [sClk, TcpLayerStepClock.stepped_eq]
  have hsClk_len : sClk.owed_len = s.owed_len := by simp only [sClk, TcpLayerStepClock.stepped_eq]
  have hsc : Tcp.step_clock mem s now = ok (TcpLayerStepClock.effNow s now, sClk) :=
    TcpLayerStepClock.step_clock_eq mem s now
  have hcnt1 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count sClk.rows = ok count := by
    rw [hsClk_rows]; exact hcnt
  have hrow1 : ∀ i : Usize, i.val < rs.length →
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row sClk.rows i = ok (rs[i.val]?.join) := by
    rw [hsClk_rows]; exact hrow
  have owedFull : ∀ {t : Tcp M Bf Rn Rw Ow} {owed : Slice Owed}, t.owed = s.owed →
      t.owed_len = s.owed_len →
      mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref t.owed = ok owed →
      t.owed_len = Slice.len owed → s.owed_len.val = (lw.view s.owed).length := by
    intro t owed ho hl view full
    rw [ho, lw.as_ref] at view
    obtain rfl := ok_inj view
    rw [hl] at full
    have := congrArg UScalar.val full
    rwa [Slice.len_val] at this
  have tickOwed : ∀ {idx : Usize} {b : Bool} {t : Tcp M Bf Rn Rw Ow},
      Tcp.tick_row_for_take mem sClk idx (TcpLayerStepClock.effNow s now) = ok (b, t) →
      t.owed = s.owed ∧ t.owed_len = s.owed_len := by
    intro idx b t tick
    obtain ⟨ho, hl⟩ := tick_row_for_take_owed sClk t idx _ b tick
    exact ⟨ho.trans hsClk_owed, hl.trans hsClk_len⟩
  have hends_of : ∀ sp dp, ends_of network sp dp = ok (match network with
        | .V4 a b => { network := .V4 b a, local_port := dp, remote_port := sp }
        | .V6 a b => { network := .V6 b a, local_port := dp, remote_port := sp }) := by
    intro sp dp
    cases network <;> rfl
  cases network <;>
  (dsimp only at hsn ⊢
   subst hsn
   cases TcpLayerTakeGeneral.to_run mem htake with
   | dropped clock decode =>
     rw [hsc] at clock
     obtain ⟨he, hs⟩ := Prod.mk.inj (ok_inj clock)
     subst he hs
     obtain ⟨e, he_rec⟩ := decode_received_rfc_with_options _ bytes _ decode
     exact Or.inl ⟨e, rfl, rfl, he_rec⟩
   | @ignored eff s1 decoded sg clock decode hsg ignore =>
     rw [hsc] at clock
     obtain ⟨he, hs⟩ := Prod.mk.inj (ok_inj clock)
     subst he hs
     obtain ⟨seg, hseg_rec, hh, -⟩ := decode_received_rfc_with_options _ bytes _ decode
     obtain ⟨-, -, gfl, -, -, -, -, -⟩ := TcpLayerArrive.seg_of_facts decoded (Slice.len bytes) sg hsg
     have hflags : seg.header.flags = TcpProtoSpec.Flags.ofNat sg.flags.val := by
       rw [hh, gfl]
     obtain ⟨syns', hsyns', hign⟩ := syn_ignored_clean dgram _ sg.flags seg hflags
     rw [hsyns] at hsyns'
     obtain rfl := ok_inj hsyns'
     rw [hign] at ignore
     have hx := ok_inj ignore
     dsimp only at hx ⊢
     exact Or.inr ⟨seg, hseg_rec,
       fun hdisc => ⟨rfl, rfl, (ingress_of_unicast dgram _ seg admitted).trans hdisc⟩,
       fun hdisc => absurd (hx.symm.trans hdisc) (by simp)⟩
   | @kept eff s1 decoded sg r s'' clock decode hsg keep found =>
     rw [hsc] at clock
     obtain ⟨he, hs⟩ := Prod.mk.inj (ok_inj clock)
     subst he
     obtain ⟨seg, hseg_rec, hh, -⟩ := decode_received_rfc_with_options _ bytes _ decode
     obtain ⟨-, -, gfl, -, -, -, -, -⟩ := TcpLayerArrive.seg_of_facts decoded (Slice.len bytes) sg hsg
     have hflags : seg.header.flags = TcpProtoSpec.Flags.ofNat sg.flags.val := by
       rw [hh, gfl]
     obtain ⟨syns', hsyns', hign⟩ := syn_ignored_clean dgram _ sg.flags seg hflags
     rw [hsyns] at hsyns'
     obtain rfl := ok_inj hsyns'
     rw [hign] at keep
     have hx := ok_inj keep
     dsimp only at hx ⊢
     refine Or.inr ⟨seg, hseg_rec, fun hdisc => absurd (hx.symm.trans hdisc) (by simp), ?_⟩
     intro hdisc
     have kept := (ingress_of_unicast dgram _ seg admitted).trans hdisc
     obtain ⟨found', hfind, -⟩ := TcpLayerDispatch.find_dispatch_rfc sClk rs _
       decoded.fields.source_port decoded.fields.destination_port _ (hends_of _ _)
       { segment := seg } (by simp [TcpProtoSpec.Lookup.discardsIngress, TcpProtoSpec.discardsBroadcast, TcpProtoSpec.discardsSyn]) count hcnt1 hlen hrow1
     have hfind' := hfind
     cases found' with
     | none =>
       rw [hh]
       cases found with
       | untaken _ overflow view full =>
         obtain rfl := TcpLayerCookie.cookie_overflow_none mem overflow
         subst hs
         exact ⟨fun _ => Or.inl ⟨Or.inl rfl, owedFull hsClk_owed hsClk_len view full⟩,
           (fun hcl' => by cases hcl'), (fun _ hrow' => by cases hrow')⟩
       | closed =>
         subst hs
         refine ⟨(fun hunt => by cases hunt), fun _ => Or.inl (fun reply hcl => ?_),
           (fun _ hrow' => by cases hrow')⟩
         obtain ⟨f2, hf2, hdisp⟩ := TcpLayerDispatch.find_dispatch_rfc sClk rs _
           decoded.fields.source_port decoded.fields.destination_port _ (hends_of _ _) _ kept count hcnt1 hlen
           hrow1
         rw [hfind] at hf2
         obtain rfl := ok_inj hf2
         exact hdisp reply hcl
       | cookie _ overflow =>
         subst hs
         rcases TcpLayerCookie.overflow_answer mem overflow with rfl | rfl | rfl
         · exact ⟨(fun h => by cases h), (fun h => by cases h), (fun _ h => by cases h)⟩
         · exact ⟨(fun h => by cases h), (fun h => by cases h), (fun _ h => by cases h)⟩
         · obtain ⟨eq, view, full⟩ := TcpLayerCookie.overflow_untaken mem lw overflow
           refine ⟨fun _ => Or.inr ⟨_, Or.inl rfl, eq, ?_, ?_⟩, (fun h => by cases h),
             (fun _ h => by cases h)⟩
           · rw [view, hsClk_owed]
           · rw [← hsClk_owed, ← hsClk_len]; exact full
       | row find => subst hs; rw [hfind'] at find; cases ok_inj find
       | gone find => subst hs; rw [hfind'] at find; cases ok_inj find
       | goneClosed find => subst hs; rw [hfind'] at find; cases ok_inj find
       | goneCookie find => subst hs; rw [hfind'] at find; cases ok_inj find
       | moved find => subst hs; rw [hfind'] at find; cases ok_inj find
     | some idx0 =>
       suffices hres : Arrived.Row idx0 = arrived ∨
           (arrived = .Untaken ∧ (∃ b_exp, Tcp.tick_row_for_take mem sClk idx0 (TcpLayerStepClock.effNow s now) = ok (b_exp, s')) ∧ s.owed_len.val = (lw.view s.owed).length) ∨
           (arrived ≠ .Untaken ∧ ∃ s1, Tcp.tick_row_for_take mem sClk idx0 (TcpLayerStepClock.effNow s now) = ok (true, s1)) ∨
           (∃ listener afterTick offers, arrived = .Row listener ∧
             Tcp.tick_row_for_take mem sClk idx0 (TcpLayerStepClock.effNow s now) = ok (false, afterTick) ∧
             Tcp.time_wait_handoff mem afterTick idx0 _ decoded.fields.source_port
               decoded.fields.destination_port sg decoded.options.mss 0#u32 = ok (offers, some listener)) ∨
           (arrived = .Untaken ∧ ∃ t, Tcp.tick_row_for_take mem sClk idx0
               (TcpLayerStepClock.effNow s now) = ok (true, t) ∧
             s' = { t with owed := s'.owed } ∧ lw.view s'.owed = lw.view s.owed ∧
             (lw.view s.owed).length ≤ s.owed_len.val) by
         rw [hh]
         obtain ⟨f2, hf2, hdisp⟩ := TcpLayerDispatch.find_dispatch_rfc sClk rs _
           decoded.fields.source_port decoded.fields.destination_port _ (hends_of _ _) _ kept count hcnt1 hlen
           hrow1
         rw [hfind] at hf2
         obtain rfl := ok_inj hf2
         rcases hres with he1 | ⟨rfl, ⟨b_exp, htick⟩, hfull⟩ | ⟨hne, s1, htick⟩ |
             ⟨listener, afterTick, offers, target, htick, selected⟩ | ⟨rfl, t, htick, eq, view, full⟩
         · refine ⟨fun hunt => absurd (he1.trans hunt) (by simp),
             fun hcl' => absurd (he1.trans hcl') (by simp),
             fun idx hrow' => Or.inl ?_⟩
           have eidx : idx0 = idx := by
             have := he1.trans hrow'
             injection this
           subst eidx
           exact hdisp
         · refine ⟨fun _ => Or.inl ⟨Or.inr ⟨idx0, b_exp, hdisp.1, htick⟩, hfull⟩, fun h => ?_,
             fun _ h => ?_⟩ <;> cases h
         · exact ⟨fun hunt => absurd hunt hne,
             fun _ => Or.inr ⟨idx0, s1, hdisp.1, htick⟩,
             fun _ _ => Or.inr (Or.inl ⟨idx0, s1, hdisp.1, htick⟩)⟩
         · refine ⟨fun hunt => absurd (target.symm.trans hunt) (by simp),
             fun hcl => absurd (target.symm.trans hcl) (by simp), fun idx row => Or.inr (Or.inr ?_)⟩
           have same : listener = idx := by
             have := target.symm.trans row
             injection this
           subst same
           exact ⟨idx0, afterTick, decoded, sg, offers, hdisp, decode, hsg, hfind, htick, selected⟩
         · exact ⟨fun _ => Or.inr ⟨t, Or.inr ⟨idx0, hdisp.1, htick⟩, eq, view, full⟩,
             (fun h => by cases h), (fun _ h => by cases h)⟩
       cases found with
       | untaken find => subst hs; rw [hfind'] at find; cases ok_inj find
       | closed find => subst hs; rw [hfind'] at find; cases ok_inj find
       | cookie find => subst hs; rw [hfind'] at find; cases ok_inj find
       | row find tick confirm atRow =>
         subst hs
         rw [hfind'] at find
         cases ok_inj find
         obtain ⟨ho, hl⟩ := tickOwed tick
         rcases TcpLayerCookieListenSplit.atRow_after_confirm rowsLawful
           (TcpLayerSackInv.lawfulOfSlice bufLawful) confirm atRow with rfl | seated
         swap
         · exact Or.inl seated.symm
         cases atRow with
         | refused _ view full => exact Or.inr (Or.inl ⟨rfl, ⟨false, tick⟩, owedFull ho hl view full⟩)
         | refusedSyn _ view full => exact Or.inr (Or.inl ⟨rfl, ⟨false, tick⟩, owedFull ho hl view full⟩)
         | @taken offers handed _ _ _ _ selected _ _ _ _ =>
           cases handed with
           | none => exact Or.inl rfl
           | some listener => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨listener, _, offers, rfl, tick, selected⟩)))
       | gone find tick _ overflow view _ full =>
         obtain rfl := TcpLayerCookie.cookie_overflow_none mem overflow
         subst hs
         rw [hfind'] at find
         cases ok_inj find
         obtain ⟨ho, hl⟩ := tickOwed tick
         exact Or.inr (Or.inl ⟨rfl, ⟨true, tick⟩, owedFull ho hl view full⟩)
       | goneClosed find tick =>
         subst hs
         rw [hfind'] at find
         cases ok_inj find
         exact Or.inr (Or.inr (Or.inl ⟨(fun hunt => by cases hunt), _, tick⟩))
       | goneCookie find tick _ overflow =>
         subst hs
         rw [hfind'] at find
         cases ok_inj find
         obtain ⟨ho, hl⟩ := tickOwed tick
         rcases TcpLayerCookie.overflow_answer mem overflow with rfl | rfl | rfl
         · exact Or.inr (Or.inr (Or.inl ⟨(fun h => by cases h), _, tick⟩))
         · exact Or.inr (Or.inr (Or.inl ⟨(fun h => by cases h), _, tick⟩))
         · obtain ⟨eq, view, full⟩ := TcpLayerCookie.overflow_untaken mem lw overflow
           refine Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, _, tick, eq, ?_, ?_⟩)))
           · rw [view, ho]
           · rw [← ho, ← hl]; exact full
       | moved find tick _ confirm atRow =>
         subst hs
         rw [hfind'] at find
         cases ok_inj find
         obtain ⟨ho, hl⟩ := tickOwed tick
         rcases TcpLayerCookieListenSplit.atRow_after_confirm rowsLawful
           (TcpLayerSackInv.lawfulOfSlice bufLawful) confirm atRow with rfl | seated
         swap
         · exact Or.inr (Or.inr (Or.inl ⟨(fun h => by rw [seated] at h; cases h), _, tick⟩))
         cases atRow with
         | taken => exact Or.inr (Or.inr (Or.inl ⟨(fun hunt => by cases hunt), _, tick⟩))
         | refused _ view full => exact Or.inr (Or.inl ⟨rfl, ⟨true, tick⟩, owedFull ho hl view full⟩)
         | refusedSyn _ view full => exact Or.inr (Or.inl ⟨rfl, ⟨true, tick⟩, owedFull ho hl view full⟩))

private theorem take_predicted_from_general {mem : memory.Memory M Bf Rn Rw Ow}
    (lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_OwedSliceOwedInst
      mem.coreconvertAsMutSelf_OwedSliceOwedInst)
    (rowsLawful : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (bufLawful : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst)
    (s s' : Tcp M Bf Rn Rw Ow) (rs : List (Option (conn.Conn Bf Rn))) (count : Usize)
    (dgram : fictionet_interface_datagrams.Datagram (Slice U8))
    (network : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns) (now : U64)
    (arrived : Arrived)
    (hcnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count)
    (hlen : count.val = rs.length)
    (hrow : ∀ i : Usize, i.val < rs.length →
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok (rs[i.val]?.join))
    (admitted : UnicastDestination dgram network)
    (hsyns : syns_of dgram = ok syns)
    (hg : Tcp.take_general mem (TcpLayerStepClock.stepped s now)
      network bytes syns false (TcpLayerStepClock.effNow s now) = ok (arrived, s')) :
    let sClk := TcpLayerStepClock.stepped s now
    (∃ e, arrived = .Dropped ∧
        (s' = sClk ∨ ∃ idx r back st',
          idx.val < rs.length ∧ rs[idx.val]? = some (some r) ∧
          mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows idx = ok (some r, back) ∧
          s' = { sClk with rows := back (some { r with recv_buffer.storage := st' }) }) ∧
        TcpProtoSpec.Received net⟦network⟧ ⟪bytes.val⟫ (.drop e)) ∨
    (∃ seg, TcpProtoSpec.Received net⟦network⟧ ⟪bytes.val⟫ (.accept seg) ∧
        let arr := inArrival(dgram, network, seg)
        let pair := inPair(network, seg)
        (TcpProtoSpec.discardsSyn arr = true →
          arrived = .Ignored ∧ s' = sClk ∧
          TcpProtoSpec.Lookup.Dispatch (rowsRecords rs) pair arr .ignored) ∧
        (TcpProtoSpec.discardsSyn arr = false →
          (arrived = .Untaken →
            ((s' = sClk ∨ ∃ idx0 b_exp, idx0.val < rs.length ∧
              Tcp.tick_row_for_take mem sClk idx0 (TcpLayerStepClock.effNow s now) = ok (b_exp, s')) ∧
              s.owed_len.val = (lw.view s.owed).length) ∨
            cookieUntaken(mem, lw, s, s', sClk, rs, TcpLayerStepClock.effNow s now)) ∧
          (arrived = .Closed →
            (∀ reply, TcpProtoSpec.ClosedOk arr reply →
              TcpProtoSpec.Lookup.Dispatch (rowsRecords rs) pair arr (.closed reply)) ∨
            (∃ idx0 s1, idx0.val < rs.length ∧
              Tcp.tick_row_for_take mem sClk idx0 (TcpLayerStepClock.effNow s now) = ok (true, s1))) ∧
          (∀ idx, arrived = .Row idx →
            dispatchAt(rs, pair, arr, idx) ∨
            (∃ idx0 s1, idx0.val < rs.length ∧
              Tcp.tick_row_for_take mem sClk idx0 (TcpLayerStepClock.effNow s now) = ok (true, s1)) ∨
            handoffTo(mem, sClk, rs, network, bytes, TcpLayerStepClock.effNow s now, pair, arr, idx)))) := by
  have htg_clk : Tcp.take_general mem (TcpLayerStepClock.stepped s now)
      network bytes syns false (TcpLayerStepClock.effNow s now) =
      Tcp.take_general mem s network bytes syns false now := by
    rw [TcpLayerStepClock.stepped_eq]
    exact (TcpLayerTakeGeneral.take_general_step mem s network bytes syns false now).symm
  rw [htg_clk] at hg
  cases network with
  | V4 ns nd =>
    rcases take_general_dispatch_core lw rowsLawful bufLawful s s' rs count dgram (.V4 ns nd) _ bytes syns false now arrived
        rfl hcnt hlen hrow admitted hsyns hg with ⟨e, h1, h2, h3⟩ | hres
    · exact Or.inl ⟨e, h1, Or.inl h2, h3⟩
    · exact Or.inr hres
  | V6 ns nd =>
    rcases take_general_dispatch_core lw rowsLawful bufLawful s s' rs count dgram (.V6 ns nd) _ bytes syns false now arrived
        rfl hcnt hlen hrow admitted hsyns hg with ⟨e, h1, h2, h3⟩ | hres
    · exact Or.inl ⟨e, h1, Or.inl h2, h3⟩
    · exact Or.inr hres

/-- A segment whose control bits are ACK alone, among SYN, RST, FIN, URG,
ECE, CWR and ACK, carries no SYN. -/
private theorem syn_clear_of_ack_only (f : U8)
    (h : (f &&& (arrive.SYN ||| arrive.RST ||| arrive.FIN ||| arrive.URG ||| arrive.ECE |||
      arrive.CWR ||| arrive.ACK)) = arrive.ACK) : (f &&& arrive.SYN) = 0#u8 := by
  have hm : (arrive.SYN ||| arrive.RST ||| arrive.FIN ||| arrive.URG ||| arrive.ECE |||
      arrive.CWR ||| arrive.ACK) = 247#u8 := by
    rw [arrive.SYN_eq, arrive.RST_eq, arrive.FIN_eq, arrive.URG_eq, arrive.ECE_eq, arrive.CWR_eq,
      arrive.ACK_eq]; decide
  rw [hm, arrive.ACK_eq] at h
  rw [arrive.SYN_eq]
  have hv := congrArg UScalar.val h
  rw [UScalar.val_and] at hv
  apply UScalar.eq_of_val_eq
  rw [UScalar.val_and]
  have h247 : (247#u8 : U8).val = 247 := rfl
  have h16 : (16#u8 : U8).val = 16 := rfl
  have h2 : (2#u8 : U8).val = 2 := rfl
  have h0 : (0#u8 : U8).val = 0 := rfl
  rw [h247, h16] at hv
  rw [h2, h0, show (2 : Nat) = 247 &&& 2 by decide, ← Nat.land_assoc, hv]
  decide

/-- The general path given the row a lookup made before it (`Found at_`), on
the stepped host: the row the lookup named is the segment's dispatch target
(`named`), and the segment carries no SYN, so no TIME-WAIT hand-off moves it.
It answers as `take_predicted_from_general` says the path with its own lookup does. -/
private theorem looked_found_dispatch {mem : memory.Memory M Bf Rn Rw Ow}
    (lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_OwedSliceOwedInst
      mem.coreconvertAsMutSelf_OwedSliceOwedInst)
    (rowsLawful : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (bufLawful : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst)
    (s s' : Tcp M Bf Rn Rw Ow) (rs : List (Option (conn.Conn Bf Rn)))
    (dgram : fictionet_interface_datagrams.Datagram (Slice U8))
    (network : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns) (now : U64)
    (arrived : Arrived) (at_ : Usize) (sp dp : U16) (ends : conn.Ends)
    (hends : ends_of network sp dp = ok ends)
    (admitted : UnicastDestination dgram network)
    (hsyns : syns_of dgram = ok syns)
    (ports : ∀ d, fictionet_proto_tcp.segment.decode_received network bytes = ok (.Ok d) →
      d.fields.source_port = sp ∧ d.fields.destination_port = dp)
    (noSyn : ∀ d sg, fictionet_proto_tcp.segment.decode_received network bytes = ok (.Ok d) →
      arrive.seg_of d (Slice.len bytes) = ok sg → (sg.flags &&& arrive.SYN) = 0#u8)
    (named : ∀ arr : TcpProtoSpec.Arrival, TcpProtoSpec.Lookup.discardsIngress arr = false →
      at_.val < rs.length ∧ ∃ r, rs[at_.val]? = some (some r) ∧
        ((r.incarnation.state ≠ .Closed ∧ r.incarnation.state ≠ .Listen ∧
            TcpProtoSpec.Lookup.Dispatch (rowsRecords rs) (endsPair ends) arr (.tcb (endsPair ends))) ∨
         (r.incarnation.state = .Listen ∧
            TcpProtoSpec.Lookup.Dispatch (rowsRecords rs) (endsPair ends) arr (.listen (rowAwaits r)))))
    (hg : Tcp.take_general_looked mem (TcpLayerStepClock.stepped s now)
      network bytes syns false (TcpLayerStepClock.effNow s now) 0#u32 (.Found at_) = ok (arrived, s')) :
    let sClk := TcpLayerStepClock.stepped s now
    (∃ e, arrived = .Dropped ∧
        (s' = sClk ∨ ∃ idx r back st',
          idx.val < rs.length ∧ rs[idx.val]? = some (some r) ∧
          mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows idx = ok (some r, back) ∧
          s' = { sClk with rows := back (some { r with recv_buffer.storage := st' }) }) ∧
        TcpProtoSpec.Received net⟦network⟧ ⟪bytes.val⟫ (.drop e)) ∨
    (∃ seg, TcpProtoSpec.Received net⟦network⟧ ⟪bytes.val⟫ (.accept seg) ∧
        let arr := inArrival(dgram, network, seg)
        let pair := inPair(network, seg)
        (TcpProtoSpec.discardsSyn arr = true →
          arrived = .Ignored ∧ s' = sClk ∧
          TcpProtoSpec.Lookup.Dispatch (rowsRecords rs) pair arr .ignored) ∧
        (TcpProtoSpec.discardsSyn arr = false →
          (arrived = .Untaken →
            ((s' = sClk ∨ ∃ idx0 b_exp, idx0.val < rs.length ∧
              Tcp.tick_row_for_take mem sClk idx0 (TcpLayerStepClock.effNow s now) = ok (b_exp, s')) ∧
              s.owed_len.val = (lw.view s.owed).length) ∨
            cookieUntaken(mem, lw, s, s', sClk, rs, TcpLayerStepClock.effNow s now)) ∧
          (arrived = .Closed →
            (∀ reply, TcpProtoSpec.ClosedOk arr reply →
              TcpProtoSpec.Lookup.Dispatch (rowsRecords rs) pair arr (.closed reply)) ∨
            (∃ idx0 s1, idx0.val < rs.length ∧
              Tcp.tick_row_for_take mem sClk idx0 (TcpLayerStepClock.effNow s now) = ok (true, s1))) ∧
          (∀ idx, arrived = .Row idx →
            dispatchAt(rs, pair, arr, idx) ∨
            (∃ idx0 s1, idx0.val < rs.length ∧
              Tcp.tick_row_for_take mem sClk idx0 (TcpLayerStepClock.effNow s now) = ok (true, s1)) ∨
            handoffTo(mem, sClk, rs, network, bytes, TcpLayerStepClock.effNow s now, pair, arr, idx)))) := by
  let sClk : Tcp M Bf Rn Rw Ow := TcpLayerStepClock.stepped s now
  have hsClk_owed : sClk.owed = s.owed := by simp only [sClk, TcpLayerStepClock.stepped_eq]
  have hsClk_len : sClk.owed_len = s.owed_len := by simp only [sClk, TcpLayerStepClock.stepped_eq]
  have owedFull : ∀ {t : Tcp M Bf Rn Rw Ow} {owed : Slice Owed}, t.owed = s.owed →
      t.owed_len = s.owed_len →
      mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref t.owed = ok owed →
      t.owed_len = Slice.len owed → s.owed_len.val = (lw.view s.owed).length := by
    intro t owed ho hl view full
    rw [ho, lw.as_ref] at view
    obtain rfl := ok_inj view
    rw [hl] at full
    have := congrArg UScalar.val full
    rwa [Slice.len_val] at this
  have tickOwed : ∀ {idx : Usize} {b : Bool} {t : Tcp M Bf Rn Rw Ow},
      Tcp.tick_row_for_take mem sClk idx (TcpLayerStepClock.effNow s now) = ok (b, t) →
      t.owed = s.owed ∧ t.owed_len = s.owed_len := by
    intro idx b t tick
    obtain ⟨ho, hl⟩ := tick_row_for_take_owed sClk t idx _ b tick
    exact ⟨ho.trans hsClk_owed, hl.trans hsClk_len⟩
  have hends_of : ∀ sp dp, ends_of network sp dp = ok (match (generalizing := false) network with
        | .V4 a b => { network := .V4 b a, local_port := dp, remote_port := sp }
        | .V6 a b => { network := .V6 b a, local_port := dp, remote_port := sp }) := by
    intro sp dp
    cases network <;> rfl
  have noHandoff : ∀ {afterTick : Tcp M Bf Rn Rw Ow} {d : fictionet_proto_tcp.segment.Decoded}
      {sg : arrive.Seg} {offers : Bool} {listener : Usize},
      fictionet_proto_tcp.segment.decode_received network bytes = ok (.Ok d) →
      arrive.seg_of d (Slice.len bytes) = ok sg →
      Tcp.time_wait_handoff mem afterTick at_ network d.fields.source_port d.fields.destination_port sg
        d.options.mss 0#u32 = ok (offers, some listener) → False := by
    intro afterTick d sg offers listener decode hsg selected
    rw [TcpEffect.time_wait_handoff_eq, noSyn d sg decode hsg] at selected
    simp at selected
  obtain rfl := ok_inj (hends.symm.trans (hends_of sp dp))
  cases network <;>
  (dsimp only
   cases TcpLayerTakeGeneral.looked_to_run mem hg with
   | dropped decode =>
     obtain ⟨e, he_rec⟩ := decode_received_rfc_with_options _ bytes _ decode
     exact Or.inl ⟨e, rfl, Or.inl rfl, he_rec⟩
   | @ignored decoded sg decode hsg ignore =>
     obtain ⟨seg, hseg_rec, hh, -⟩ := decode_received_rfc_with_options _ bytes _ decode
     obtain ⟨-, -, gfl, -, -, -, -, -⟩ := TcpLayerArrive.seg_of_facts decoded (Slice.len bytes) sg hsg
     have hflags : seg.header.flags = TcpProtoSpec.Flags.ofNat sg.flags.val := by
       rw [hh, gfl]
     obtain ⟨syns', hsyns', hign⟩ := syn_ignored_clean dgram _ sg.flags seg hflags
     rw [hsyns] at hsyns'
     obtain rfl := ok_inj hsyns'
     rw [hign] at ignore
     have hx := ok_inj ignore
     dsimp only at hx ⊢
     exact Or.inr ⟨seg, hseg_rec,
       fun hdisc => ⟨rfl, rfl, (ingress_of_unicast dgram _ seg admitted).trans hdisc⟩,
       fun hdisc => absurd (hx.symm.trans hdisc) (by simp)⟩
   | kept decode hsg keep found =>
     rename_i decoded sg
     obtain ⟨seg, hseg_rec, hh, -⟩ := decode_received_rfc_with_options _ bytes _ decode
     obtain ⟨-, -, gfl, -, -, -, -, -⟩ := TcpLayerArrive.seg_of_facts decoded (Slice.len bytes) sg hsg
     have hflags : seg.header.flags = TcpProtoSpec.Flags.ofNat sg.flags.val := by
       rw [hh, gfl]
     obtain ⟨syns', hsyns', hign⟩ := syn_ignored_clean dgram _ sg.flags seg hflags
     rw [hsyns] at hsyns'
     obtain rfl := ok_inj hsyns'
     rw [hign] at keep
     have hx := ok_inj keep
     dsimp only at hx ⊢
     refine Or.inr ⟨seg, hseg_rec, fun hdisc => absurd (hx.symm.trans hdisc) (by simp), ?_⟩
     intro hdisc
     have kept := (ingress_of_unicast dgram _ seg admitted).trans hdisc
     obtain ⟨hsp, hdp⟩ := ports decoded decode
     have hdisp := named _ kept
     rw [hh, hsp, hdp]
     suffices hres : Arrived.Row at_ = arrived ∨
         (arrived = .Untaken ∧ (∃ b_exp, Tcp.tick_row_for_take mem sClk at_ (TcpLayerStepClock.effNow s now) = ok (b_exp, s')) ∧ s.owed_len.val = (lw.view s.owed).length) ∨
         (arrived ≠ .Untaken ∧ ∃ s1, Tcp.tick_row_for_take mem sClk at_ (TcpLayerStepClock.effNow s now) = ok (true, s1)) ∨
         (arrived = .Untaken ∧ ∃ t, Tcp.tick_row_for_take mem sClk at_
             (TcpLayerStepClock.effNow s now) = ok (true, t) ∧
           s' = { t with owed := s'.owed } ∧ lw.view s'.owed = lw.view s.owed ∧
           (lw.view s.owed).length ≤ s.owed_len.val) by
       rcases hres with he1 | ⟨rfl, ⟨b_exp, htick⟩, hfull⟩ | ⟨hne, s1, htick⟩ | ⟨rfl, t, htick, eq, view, full⟩
       · refine ⟨fun hunt => absurd (he1.trans hunt) (by simp),
           fun hcl' => absurd (he1.trans hcl') (by simp),
           fun idx hrow' => Or.inl ?_⟩
         have eidx : at_ = idx := by
           have := he1.trans hrow'
           injection this
         subst eidx
         exact hdisp
       · refine ⟨fun _ => Or.inl ⟨Or.inr ⟨at_, b_exp, hdisp.1, htick⟩, hfull⟩, fun h => ?_,
           fun _ h => ?_⟩ <;> cases h
       · exact ⟨fun hunt => absurd hunt hne,
           fun _ => Or.inr ⟨at_, s1, hdisp.1, htick⟩,
           fun _ _ => Or.inr (Or.inl ⟨at_, s1, hdisp.1, htick⟩)⟩
       · exact ⟨fun _ => Or.inr ⟨t, Or.inr ⟨at_, hdisp.1, htick⟩, eq, view, full⟩,
           (fun h => by cases h), (fun _ h => by cases h)⟩
     cases found with
     | untaken find => simp [TcpLayerTakeGeneral.lookOf] at find
     | closed find => simp [TcpLayerTakeGeneral.lookOf] at find
     | cookie find => simp [TcpLayerTakeGeneral.lookOf] at find
     | row find tick confirm atRow =>
       simp only [TcpLayerTakeGeneral.lookOf, Result.ok.injEq, Option.some.injEq] at find
       subst find
       obtain ⟨ho, hl⟩ := tickOwed tick
       rcases TcpLayerCookieListenSplit.atRow_after_confirm rowsLawful
         (TcpLayerSackInv.lawfulOfSlice bufLawful) confirm atRow with rfl | seated
       swap
       · exact Or.inl seated.symm
       cases atRow with
       | refused _ view full => exact Or.inr (Or.inl ⟨rfl, ⟨false, tick⟩, owedFull ho hl view full⟩)
       | refusedSyn _ view full => exact Or.inr (Or.inl ⟨rfl, ⟨false, tick⟩, owedFull ho hl view full⟩)
       | @taken offers handed _ _ _ _ selected _ _ _ _ =>
         cases handed with
         | none => exact Or.inl rfl
         | some listener => exact (noHandoff decode hsg selected).elim
     | gone find tick _ overflow view _ full =>
       obtain rfl := TcpLayerCookie.cookie_overflow_none mem overflow
       simp only [TcpLayerTakeGeneral.lookOf, Result.ok.injEq, Option.some.injEq] at find
       subst find
       obtain ⟨ho, hl⟩ := tickOwed tick
       exact Or.inr (Or.inl ⟨rfl, ⟨true, tick⟩, owedFull ho hl view full⟩)
     | goneClosed find tick =>
       simp only [TcpLayerTakeGeneral.lookOf, Result.ok.injEq, Option.some.injEq] at find
       subst find
       exact Or.inr (Or.inr (Or.inl ⟨(fun hunt => by cases hunt), _, tick⟩))
     | goneCookie find tick _ overflow =>
       simp only [TcpLayerTakeGeneral.lookOf, Result.ok.injEq, Option.some.injEq] at find
       subst find
       obtain ⟨ho, hl⟩ := tickOwed tick
       rcases TcpLayerCookie.overflow_answer mem overflow with rfl | rfl | rfl
       · exact Or.inr (Or.inr (Or.inl ⟨(fun h => by cases h), _, tick⟩))
       · exact Or.inr (Or.inr (Or.inl ⟨(fun h => by cases h), _, tick⟩))
       · obtain ⟨eq, view, full⟩ := TcpLayerCookie.overflow_untaken mem lw overflow
         refine Or.inr (Or.inr (Or.inr ⟨rfl, _, tick, eq, ?_, ?_⟩))
         · rw [view, ho]
         · rw [← ho, ← hl]; exact full
     | moved find tick _ confirm atRow =>
       simp only [TcpLayerTakeGeneral.lookOf, Result.ok.injEq, Option.some.injEq] at find
       subst find
       obtain ⟨ho, hl⟩ := tickOwed tick
       rcases TcpLayerCookieListenSplit.atRow_after_confirm rowsLawful
         (TcpLayerSackInv.lawfulOfSlice bufLawful) confirm atRow with rfl | seated
       swap
       · exact Or.inr (Or.inr (Or.inl ⟨(fun h => by rw [seated] at h; cases h), _, tick⟩))
       cases atRow with
       | taken => exact Or.inr (Or.inr (Or.inl ⟨(fun hunt => by cases hunt), _, tick⟩))
       | refused _ view full => exact Or.inr (Or.inl ⟨rfl, ⟨true, tick⟩, owedFull ho hl view full⟩)
       | refusedSyn _ view full => exact Or.inr (Or.inl ⟨rfl, ⟨true, tick⟩, owedFull ho hl view full⟩))

private theorem take_predicted_finish_bad
    (network : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (header_len : Usize)
    (h20 : 20 ≤ bytes.length)
    (hmax : bytes.length ≤ TcpProtoSpec.maxSegmentLen (TcpSegmentRfc.netOf network))
    (hhl_cases : header_len.val = 20 ∨ header_len.val = 32)
    (hhl_le_len : header_len.val ≤ bytes.length)
    (hdo_eq : (TcpProtoSpec.parseHeader ⟪bytes.val⟫).dataOffset = header_len.val / 4)
    (sum_all : fictionet_codec.checksum.Internet) (v : U16)
    (hholds : CodecMeaning.Holds sum_all (TcpSegmentRfc.pseudoBytes network bytes.length ++ bytes.val))
    (hv : fictionet_codec.checksum.Internet.value sum_all = ok v)
    (hne0 : v ≠ 0#u16) :
    TcpProtoSpec.decode net⟦network⟧ ⟪bytes.val⟫ = .error .badChecksum := by
  have hnet_eq : TcpSegmentRfc.netOf network = net⟦network⟧ := by cases network <;> rfl
  have htb_eq : TcpSegmentRfc.tb bytes.val = ⟪bytes.val⟫ := rfl
  have hck : TcpProtoSpec.checksumOk net⟦network⟧ ⟪bytes.val⟫ = false := by
    rw [← hnet_eq, ← htb_eq]
    cases hc : TcpProtoSpec.checksumOk (TcpSegmentRfc.netOf network) (TcpSegmentRfc.tb bytes.val)
    · rfl
    · exact absurd ((holds_value_iff_checksumOk network bytes h20 hmax sum_all v hholds hv).mpr hc) hne0
  unfold TcpProtoSpec.decode
  have hlen_tb : ⟪bytes.val⟫.length = bytes.length := by simp [Slice.length]
  have h1 : ¬ ⟪bytes.val⟫.length < TcpProtoSpec.fixedHeaderLen := by
    simp [TcpProtoSpec.fixedHeaderLen, hlen_tb]; omega
  have h2 : ¬ TcpProtoSpec.maxSegmentLen net⟦network⟧ < ⟪bytes.val⟫.length := by
    rw [← hnet_eq, hlen_tb]; omega
  have h3 : ¬ (TcpProtoSpec.parseHeader ⟪bytes.val⟫).dataOffset < 5 := by
    rw [hdo_eq]; rcases hhl_cases with e | e <;> omega
  have h4 : ¬ ⟪bytes.val⟫.length < 4 * (TcpProtoSpec.parseHeader ⟪bytes.val⟫).dataOffset := by
    rw [hdo_eq, hlen_tb]; rcases hhl_cases with e | e <;> omega
  simp only [h1, h2, h3, h4, hck, ↓reduceIte, Bool.not_false]

private theorem take_predicted_finish_good {mem : memory.Memory M Bf Rn Rw Ow}
    (lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_OwedSliceOwedInst
      mem.coreconvertAsMutSelf_OwedSliceOwedInst)
    (s s' : Tcp M Bf Rn Rw Ow) (rs : List (Option (conn.Conn Bf Rn))) (count : Usize)
    (dgram : fictionet_interface_datagrams.Datagram (Slice U8))
    (network : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (now : U64)
    (arrived : Arrived) (idx : Usize) (sp dp : U16) (ends : conn.Ends)
    (header_len : Usize) (os : List TcpProtoSpec.TcpOption)
    (_hcnt1 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count
      (TcpLayerStepClock.stepped s now).rows = ok count)
    (_hlen : count.val = rs.length)
    (_hrow1 : ∀ i : Usize, i.val < rs.length →
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row
        (TcpLayerStepClock.stepped s now).rows i = ok (rs[i.val]?.join))
    (hends : ends_of network sp dp = ok ends)
    (admitted : UnicastDestination dgram network)
    (hdispAt : ∀ arr : TcpProtoSpec.Arrival, TcpProtoSpec.Lookup.discardsIngress arr = false →
      idx.val < rs.length ∧ ∃ r, rs[idx.val]? = some (some r) ∧
        ((r.incarnation.state ≠ .Closed ∧ r.incarnation.state ≠ .Listen ∧
            TcpProtoSpec.Lookup.Dispatch (rowsRecords rs) (endsPair ends) arr (.tcb (endsPair ends))) ∨
         (r.incarnation.state = .Listen ∧
            TcpProtoSpec.Lookup.Dispatch (rowsRecords rs) (endsPair ends) arr (.listen (rowAwaits r)))))
    (h20 : 20 ≤ bytes.length)
    (hmax : bytes.length ≤ TcpProtoSpec.maxSegmentLen (TcpSegmentRfc.netOf network))
    (hhl_cases : header_len.val = 20 ∨ header_len.val = 32)
    (hhl_le_len : header_len.val ≤ bytes.length)
    (hsrc : (TcpProtoSpec.parseHeader ⟪bytes.val⟫).srcPort = UInt16.ofNat sp.val)
    (hdst : (TcpProtoSpec.parseHeader ⟪bytes.val⟫).dstPort = UInt16.ofNat dp.val)
    (hdo_eq : (TcpProtoSpec.parseHeader ⟪bytes.val⟫).dataOffset = header_len.val / 4)
    (hsyn_false : (TcpProtoSpec.parseHeader ⟪bytes.val⟫).flags.syn = false)
    (_hos : TcpProtoSpec.parseOptions (TcpProtoSpec.optionArea ⟪bytes.val⟫) = .ok os)
    (sum_all : fictionet_codec.checksum.Internet) (v : U16)
    (hholds : CodecMeaning.Holds sum_all (TcpSegmentRfc.pseudoBytes network bytes.length ++ bytes.val))
    (hv : fictionet_codec.checksum.Internet.value sum_all = ok v)
    (hv0 : v = 0#u16)
    (harr : arrived = .Row idx) :
    let sClk := TcpLayerStepClock.stepped s now
    (∃ e, arrived = .Dropped ∧
        (s' = sClk ∨ ∃ idx r back st',
          idx.val < rs.length ∧ rs[idx.val]? = some (some r) ∧
          mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows idx = ok (some r, back) ∧
          s' = { sClk with rows := back (some { r with recv_buffer.storage := st' }) }) ∧
        TcpProtoSpec.Received net⟦network⟧ ⟪bytes.val⟫ (.drop e)) ∨
    (∃ seg, TcpProtoSpec.Received net⟦network⟧ ⟪bytes.val⟫ (.accept seg) ∧
        let arr := inArrival(dgram, network, seg)
        let pair := inPair(network, seg)
        (TcpProtoSpec.discardsSyn arr = true →
          arrived = .Ignored ∧ s' = sClk ∧
          TcpProtoSpec.Lookup.Dispatch (rowsRecords rs) pair arr .ignored) ∧
        (TcpProtoSpec.discardsSyn arr = false →
          (arrived = .Untaken →
            ((s' = sClk ∨ ∃ idx0 b_exp, idx0.val < rs.length ∧
              Tcp.tick_row_for_take mem sClk idx0 (TcpLayerStepClock.effNow s now) = ok (b_exp, s')) ∧
              s.owed_len.val = (lw.view s.owed).length) ∨
            cookieUntaken(mem, lw, s, s', sClk, rs, TcpLayerStepClock.effNow s now)) ∧
          (arrived = .Closed →
            (∀ reply, TcpProtoSpec.ClosedOk arr reply →
              TcpProtoSpec.Lookup.Dispatch (rowsRecords rs) pair arr (.closed reply)) ∨
            (∃ idx0 s1, idx0.val < rs.length ∧
              Tcp.tick_row_for_take mem sClk idx0 (TcpLayerStepClock.effNow s now) = ok (true, s1))) ∧
          (∀ idx, arrived = .Row idx →
            dispatchAt(rs, pair, arr, idx) ∨
            (∃ idx0 s1, idx0.val < rs.length ∧
              Tcp.tick_row_for_take mem sClk idx0 (TcpLayerStepClock.effNow s now) = ok (true, s1)) ∨
            handoffTo(mem, sClk, rs, network, bytes, TcpLayerStepClock.effNow s now, pair, arr, idx)))) := by
  have hnet_eq : TcpSegmentRfc.netOf network = net⟦network⟧ := by cases network <;> rfl
  have htb_eq : TcpSegmentRfc.tb bytes.val = ⟪bytes.val⟫ := rfl
  have hck : TcpProtoSpec.checksumOk net⟦network⟧ ⟪bytes.val⟫ = true := by
    rw [← hnet_eq, ← htb_eq]
    exact (holds_value_iff_checksumOk network bytes h20 hmax sum_all v hholds hv).mp hv0
  obtain ⟨os_tol, hos_tol⟩ := optionsTolerated_exists (TcpProtoSpec.optionArea ⟪bytes.val⟫)
  let seg0 : TcpProtoSpec.Segment :=
    { header := TcpProtoSpec.parseHeader ⟪bytes.val⟫, options := os_tol,
      data := TcpProtoSpec.payload ⟪bytes.val⟫ }
  have hrec_ok : TcpProtoSpec.Received net⟦network⟧ ⟪bytes.val⟫ (.accept seg0) := by
    have hlen_tb : ⟪bytes.val⟫.length = bytes.length := by simp [Slice.length]
    refine ⟨by simp [TcpProtoSpec.fixedHeaderLen, hlen_tb]; omega,
      by rw [← hnet_eq, hlen_tb]; exact hmax,
      by rw [hdo_eq]; rcases hhl_cases with e | e <;> omega,
      by rw [hdo_eq, hlen_tb]; rcases hhl_cases with e | e <;> omega,
      hck, rfl, rfl, hos_tol⟩
  have hdisc_false : TcpProtoSpec.discardsSyn inArrival(dgram, network, seg0) = false := by
    simp [TcpProtoSpec.discardsSyn, seg0, hsyn_false]
  refine Or.inr ⟨seg0, hrec_ok, fun h => absurd h (by rw [hdisc_false]; decide), fun _ => ?_⟩
  refine ⟨fun hunt => absurd (harr.symm.trans hunt) (by simp),
    fun hcl => absurd (harr.symm.trans hcl) (by simp), fun idx' hrow' => ?_⟩
  have eidx : idx = idx' := by
    have := harr.symm.trans hrow'; injection this
  subst eidx
  have hdisp := hdispAt inArrival(dgram, network, seg0)
    ((ingress_of_unicast dgram network seg0 admitted).trans hdisc_false)
  have hpair_eq : ∀ (x : TcpProtoSpec.Lookup.Pair AddressesRoutes.Address),
      x = endsPair ends → x = inPair(network, seg0) := fun x hx => by
    rw [hx]
    cases network <;> unfold ends_of at hends <;> obtain rfl := ok_inj hends <;>
      simp [seg0, hsrc, hdst]
  rcases hdisp with ⟨h1, r, hr, ⟨ha, hb, hd⟩ | ⟨ha, hd⟩⟩
  · refine Or.inl ⟨h1, r, hr, Or.inl ⟨ha, hb, ?_⟩⟩
    rwa [← hpair_eq _ rfl]
  · refine Or.inl ⟨h1, r, hr, Or.inr ⟨ha, ?_⟩⟩
    rwa [← hpair_eq _ rfl]

/-- Whole-host `Tcp.take` against `rfc/tcp` (`Received`, `discardsSyn`,
`Lookup.Dispatch`, and `ClosedOk`), at any cookie key:
* An untaken arrival met a full owed queue. The clock and any due row tick are read back;
  or, with no row and the port kept by SYN cookies (RFC 4987 §3.6), the cookie <SYN,ACK>
  met a full owed queue, which is written back with the contents it was read with.
* Malformed / bad-checksum bytes: returns `Arrived.Dropped`, leaves `s`
  unchanged (or, on a speculative RX copy checksum failure, touches only the
  free bytes in the matched connection's `recv.buffer.storage`), and satisfies
  `TcpProtoSpec.Received ... (.drop e)`.
* Decoded segment discarded by MUST-57 / MUST-63 (`discardsSyn = true`):
  returns `Arrived.Ignored`, leaves `s` unchanged, and meets
  `Lookup.Dispatch ... .ignored`.
* Decoded non-discarded segment:
  - `Arrived.Closed`: no TCB or listener matches, meeting
    `Lookup.Dispatch ... (.closed reply)` for every `ClosedOk` reply.
  - `Arrived.Row idx`: matches either an exact TCB (`Lookup.Dispatch ... (.tcb pair)`)
    or a listener with no matching TCB (`Lookup.Dispatch ... (.listen l)`).
    A cookie confirmation the listener seats is taken at that listener's slot.
    A prior match can also be redirected by an expiring tick or a TIME-WAIT handoff.
    For a handoff, the receipt ties the original lookup and non-expiring tick to
    the listener chosen for the segment decoded from the same bytes. -/
theorem take_dispatch_rfc {mem : memory.Memory M Bf Rn Rw Ow}
    (lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_OwedSliceOwedInst
      mem.coreconvertAsMutSelf_OwedSliceOwedInst)
    (rowsLawful : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (bufLawful : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst)
    (s s' : Tcp M Bf Rn Rw Ow) (rs : List (Option (conn.Conn Bf Rn))) (count : Usize)
    (dgram : fictionet_interface_datagrams.Datagram (Slice U8))
    (network : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns) (now : U64)
    (arrived : Arrived)
    (hcnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count)
    (hlen : count.val = rs.length)
    (hrow : ∀ i : Usize, i.val < rs.length →
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok (rs[i.val]?.join))
    (hrm : ∀ i : Usize, i.val < rs.length →
      ∃ back, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows i = ok (rs[i.val]?.join, back) ∧
        back (rs[i.val]?.join) = s.rows)
    (hcache : ∀ r, some r ∈ rs → r.incarnation.state = .Established →
      (∃ pc, fictionet_proto_tcp.segment.pseudo_const r.incarnation.ends.network = ok pc ∧
        r.incarnation.tx_base_sum.val = pc.val + r.incarnation.ends.local_port.val + r.incarnation.ends.remote_port.val) ∧
      fictionet_proto_tcp.segment.max_segment_len r.incarnation.ends.network = ok r.incarnation.tx_max_len)
    (admitted : (dgram.directed_broadcast ||
      (match dgram.link with | .Unicast => false | _ => true) ||
      (match network with
        | .V4 src dst => TcpProtoSpec.Network.ipv4 dst.bv src.bv
        | .V6 src dst => TcpProtoSpec.Network.ipv6 dst.bv src.bv).localGroup) = false)
    (hsyns : syns_of dgram = ok syns)
    (htake : Tcp.take mem s network bytes syns now = ok (arrived, s')) :
    let now' := if now.val < U64.max then now else 18446744073709551614#u64
    let sClk := if now' > s.clock then { s with clock := now' } else s
    let nowClk := if now' > s.clock then now' else s.clock
    (∃ e, arrived = .Dropped ∧
        (s' = sClk ∨ ∃ idx r back st',
          idx.val < rs.length ∧ rs[idx.val]? = some (some r) ∧
          mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows idx = ok (some r, back) ∧
          s' = { sClk with rows := back (some { r with recv_buffer.storage := st' }) }) ∧
        TcpProtoSpec.Received net⟦network⟧ ⟪bytes.val⟫ (.drop e)) ∨
    (∃ seg, TcpProtoSpec.Received net⟦network⟧ ⟪bytes.val⟫ (.accept seg) ∧
        let arr := inArrival(dgram, network, seg)
        let pair := inPair(network, seg)
        (TcpProtoSpec.discardsSyn arr = true →
          arrived = .Ignored ∧ s' = sClk ∧
          TcpProtoSpec.Lookup.Dispatch (rowsRecords rs) pair arr .ignored) ∧
        (TcpProtoSpec.discardsSyn arr = false →
          (arrived = .Untaken →
            ((s' = sClk ∨ ∃ idx0 b_exp, idx0.val < rs.length ∧
              Tcp.tick_row_for_take mem sClk idx0 nowClk = ok (b_exp, s')) ∧
              s.owed_len.val = (lw.view s.owed).length) ∨
            cookieUntaken(mem, lw, s, s', sClk, rs, nowClk)) ∧
          (arrived = .Closed →
            (∀ reply, TcpProtoSpec.ClosedOk arr reply →
              TcpProtoSpec.Lookup.Dispatch (rowsRecords rs) pair arr (.closed reply)) ∨
            (∃ idx0 s1, idx0.val < rs.length ∧
              Tcp.tick_row_for_take mem sClk idx0 nowClk = ok (true, s1))) ∧
          (∀ idx, arrived = .Row idx →
            dispatchAt(rs, pair, arr, idx) ∨
            (∃ idx0 s1, idx0.val < rs.length ∧
              Tcp.tick_row_for_take mem sClk idx0 nowClk = ok (true, s1)) ∨
            handoffTo(mem, sClk, rs, network, bytes, nowClk, pair, arr, idx)))) := by
  let sClk : Tcp M Bf Rn Rw Ow := TcpLayerStepClock.stepped s now
  have hsClk_rows : sClk.rows = s.rows := by simp only [sClk, TcpLayerStepClock.stepped_eq]
  have hsClk_eta : { sClk with rows := s.rows } = sClk := by rw [← hsClk_rows]
  have hsClk_owed : sClk.owed = s.owed := by simp only [sClk, TcpLayerStepClock.stepped_eq]
  have hsClk_len : sClk.owed_len = s.owed_len := by simp only [sClk, TcpLayerStepClock.stepped_eq]
  have hsc : Tcp.step_clock mem s now = ok (TcpLayerStepClock.effNow s now, sClk) :=
    TcpLayerStepClock.step_clock_eq mem s now
  have hcnt1 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count sClk.rows = ok count := by
    rw [hsClk_rows]; exact hcnt
  have hrow1 : ∀ i : Usize, i.val < rs.length →
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row sClk.rows i = ok (rs[i.val]?.join) := by
    rw [hsClk_rows]; exact hrow
  have from_general : Tcp.take_general mem sClk network bytes syns false
      (TcpLayerStepClock.effNow s now) = ok (arrived, s') → _ :=
    take_predicted_from_general lw rowsLawful bufLawful s s' rs count dgram network bytes syns now arrived hcnt hlen hrow admitted hsyns
  unfold Tcp.take at htake
  rw [hsc, bind_ok] at htake
  dsimp only at htake
  have hite_cases : ∀ {α : Type} {p : Prop} [Decidable p] {a b : Result α} {r : α},
      (if p then a else b) = ok r → (p ∧ a = ok r) ∨ (¬ p ∧ b = ok r) := by
    intro α p _ a b r h
    by_cases hp : p
    · left; exact ⟨hp, by rwa [ite_eq_left_iff.mpr (fun hn => absurd hp hn)] at h⟩
    · right; exact ⟨hp, by rwa [ite_eq_right_iff.mpr (fun hp' => absurd hp' hp)] at h⟩
  have unlooked : Tcp.take_general mem sClk network bytes syns false (TcpLayerStepClock.effNow s now) =
      Tcp.take_general_looked mem sClk network bytes syns false (TcpLayerStepClock.effNow s now) 0#u32
        .Unlooked :=
    TcpLayerTakeGeneralLooked.take_general_eq_looked mem sClk _ network bytes syns false
      (TcpLayerStepClock.stepped_clock s now)
  rcases hite_cases htake with ⟨hge20, htake⟩ | ⟨-, htake⟩
  swap
  · exact from_general (unlooked.trans htake)
  have h20 : 20 ≤ bytes.length := by simpa [Slice.len_val, TcpLayerArrive.uscalar_le_iff] using hge20
  obtain ⟨w0, hw0, htake'⟩ := bind_ok_inv htake; clear htake; rename' htake' => htake
  obtain ⟨i2, hi2, htake'⟩ := bind_ok_inv htake; clear htake; rename' htake' => htake
  simp only [lift, bind_ok] at htake
  obtain ⟨seq_wire, hseqw, htake'⟩ := bind_ok_inv htake; clear htake; rename' htake' => htake
  obtain ⟨ack_wire, hackw, htake'⟩ := bind_ok_inv htake; clear htake; rename' htake' => htake
  obtain ⟨w3, hw3, htake'⟩ := bind_ok_inv htake; clear htake; rename' htake' => htake
  obtain ⟨i4, hi4, htake'⟩ := bind_ok_inv htake; clear htake; rename' htake' => htake
  obtain ⟨i5, hi5, htake'⟩ := bind_ok_inv htake; clear htake; rename' htake' => htake
  obtain ⟨w4, hw4, htake'⟩ := bind_ok_inv htake; clear htake; rename' htake' => htake
  obtain ⟨header_len, hhlen, htake'⟩ := bind_ok_inv htake; clear htake; rename' htake' => htake
  rcases hite_cases htake with ⟨hhdr_ok, htake⟩ | ⟨-, htake⟩
  swap
  · exact from_general (unlooked.trans htake)
  · obtain ⟨o, ho, htake'⟩ := bind_ok_inv htake; clear htake; rename' htake' => htake
    let sp : U16 := UScalar.cast UScalarTy.U16 i2
    let dp : U16 := UScalar.cast UScalarTy.U16 (w0 &&& 65535#u32)
    have ports : ∀ d, fictionet_proto_tcp.segment.decode_received network bytes = ok (.Ok d) →
        d.fields.source_port = sp ∧ d.fields.destination_port = dp := fun d hd =>
      let facts := TcpLayerTopDataTakePredictedDecode.predicted_seg network bytes d hd w0 seq_wire ack_wire w3
        i2 i4 i5 header_len hw0 hseqw hackw hw3 hi2 hi4 hi5 hhlen
      ⟨facts.1, facts.2.1⟩
    have noSyn : ∀ d sg, fictionet_proto_tcp.segment.decode_received network bytes = ok (.Ok d) →
        arrive.seg_of d (Slice.len bytes) = ok sg → (sg.flags &&& arrive.SYN) = 0#u8 := by
      intro d sg hd hsg
      obtain ⟨-, -, sg', text, hsg', -, hseq⟩ := TcpLayerTopDataTakePredictedDecode.predicted_seg network bytes d
        hd w0 seq_wire ack_wire w3 i2 i4 i5 header_len hw0 hseqw hackw hw3 hi2 hi4 hi5 hhlen
      rw [hsg] at hsg'
      have same := ok_inj hsg'
      rw [same, hseq]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hhdr_ok
      exact syn_clear_of_ack_only _ hhdr_ok.2
    obtain ⟨ends, hends⟩ : ∃ ends, ends_of network sp dp = ok ends := by
      cases network <;> exact ⟨_, rfl⟩
    -- The row the header-predicted branch runs `take_predicted` on: the one the flow table
    -- names, or else the one the scan names; and how `take` finishes each answer.
    obtain hgen | ⟨idx, hdispAt, hendsAt, of, sf, hfast, fast_none, fast_some⟩ :
        Tcp.take_general mem sClk network bytes syns false (TcpLayerStepClock.effNow s now) =
          ok (arrived, s') ∨
        ∃ idx, (∀ arr : TcpProtoSpec.Arrival, TcpProtoSpec.Lookup.discardsIngress arr = false →
            idx.val < rs.length ∧ ∃ r, rs[idx.val]? = some (some r) ∧
              ((r.incarnation.state ≠ .Closed ∧ r.incarnation.state ≠ .Listen ∧
                  TcpProtoSpec.Lookup.Dispatch (rowsRecords rs) (endsPair ends) arr (.tcb (endsPair ends))) ∨
               (r.incarnation.state = .Listen ∧
                  TcpProtoSpec.Lookup.Dispatch (rowsRecords rs) (endsPair ends) arr (.listen (rowAwaits r))))) ∧
          (∀ row, rs[idx.val]? = some (some row) → row.incarnation.state ≠ .Closed →
            row.incarnation.state ≠ .Listen → row.ends = ends) ∧
          ∃ of sf, Tcp.take_predicted mem sClk idx bytes seq_wire ack_wire w3 w4 (UScalar.cast UScalarTy.Usize i4)
              header_len (UScalar.cast UScalarTy.U8 (i5 &&& 255#u32))
              (UScalar.cast UScalarTy.U16 (w3 &&& 65535#u32)) (TcpLayerStepClock.effNow s now) = ok (of, sf) ∧
            (∀ st0, (ok (none, st0) : Result (Option Arrived × Tcp M Bf Rn Rw Ow)) = ok (of, sf) →
              Tcp.take_general_looked mem st0 network bytes syns false (TcpLayerStepClock.effNow s now)
                0#u32 (.Found idx) = ok (arrived, s')) ∧
            (∀ a st0, (ok (some a, st0) : Result (Option Arrived × Tcp M Bf Rn Rw Ow)) = ok (of, sf) →
              arrived = a ∧ ((∀ i, a ≠ Arrived.Row i) → st0 = s')) := by
      cases o with
      | none =>
        try dsimp only at htake
        rw [TcpEffect.Tcp.take_unfiled_eq] at htake
        simp only [hw0, hi2, hseqw, hackw, hw3, hi4, hi5, hw4, hhlen, lift, bind_ok] at htake
        obtain ⟨o', ho', htake'⟩ := bind_ok_inv htake; clear htake; rename' htake' => htake
        cases o' with
        | none =>
          refine Or.inl (unlooked.trans ((TcpLayerTakeGeneralLooked.looked_missing mem sClk network bytes
            syns false _ 0#u32 (fun d hd => ?_)).symm.trans htake))
          obtain ⟨hsp, hdp⟩ := ports d hd
          rw [hsp, hdp]; exact ho'
        | some idx =>
          obtain ⟨⟨of, sf⟩, hfast, hk⟩ := bind_ok_inv htake
          simp only [uncurry_apply_pair] at hk
          refine Or.inr ⟨idx, fun arr hkept => ?_,
            fun row hidx hcl hli => find_connection_ends sClk rs network sp dp ends hends idx row hrow1 ho' hidx hcl hli,
            of, sf, hfast, ?_, ?_⟩
          · obtain ⟨f, hf, hdisp⟩ := TcpLayerDispatch.find_dispatch_rfc sClk rs network sp dp ends hends
              arr hkept count hcnt1 hlen hrow1
            rw [ho'] at hf
            obtain rfl := ok_inj hf
            exact hdisp
          · intro st0 h
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
            exact hk
          · intro a st0 h
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
            cases a <;>
              simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, eq_self_iff_true, TcpEffect.flow_of_eq] at hk
            all_goals first
              | (obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hk); exact ⟨rfl, fun _ => rfl⟩)
              | (obtain ⟨_, -, hk⟩ := bind_ok_inv hk
                 obtain ⟨rfl, -⟩ := Prod.mk.inj (ok_inj hk)
                 exact ⟨rfl, fun h => absurd rfl (h _)⟩)
      | some idx =>
        try dsimp only at htake
        obtain ⟨⟨of, sf⟩, hfast, hk⟩ := bind_ok_inv htake
        simp only [uncurry_apply_pair] at hk
        refine Or.inr ⟨idx, fun arr hkept => TcpLayerDispatch.dispatch_of_filed sClk rs network sp dp ends
            hends arr hkept count hcnt1 hlen hrow1 ho,
          fun row hidx hcl hli => filed_connection_ends sClk rs network sp dp ends hends idx row hrow1 ho hidx hcl hli,
          of, sf, hfast, ?_, ?_⟩
        · intro st0 h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
          exact hk
        · intro a st0 h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hk)
          exact ⟨rfl, fun _ => rfl⟩
    · exact from_general hgen
    · rename' hfast => htake
      have from_looked := looked_found_dispatch lw rowsLawful bufLawful s s' rs dgram network bytes syns now
        arrived idx sp dp ends hends admitted hsyns ports noSyn hdispAt
      rw [TcpEffect.Tcp.take_predicted_eq] at htake
      dsimp only at htake
      simp only [lift, bind_ok] at htake
      have fast_drop : ∀ st0, (ok (some Arrived.Dropped, st0) : Result (Option Arrived × Tcp M Bf Rn Rw Ow)) =
          ok (of, sf) → Arrived.Dropped = arrived ∧ st0 = s' := fun st0 h =>
        ⟨(fast_some _ _ h).1.symm, (fast_some _ _ h).2 (fun _ => nofun)⟩
      have fast_row : ∀ st0, (ok (some (Arrived.Row idx), st0) : Result (Option Arrived × Tcp M Bf Rn Rw Ow)) =
          ok (of, sf) → arrived = .Row idx := fun st0 h => (fast_some _ _ h).1
      have hidx_lt : idx.val < rs.length :=
        (hdispAt { segment := TcpProtoSpec.Segment.mk (TcpProtoSpec.parseHeader ⟪bytes.val⟫) [] [] }
          (by simp [TcpProtoSpec.Lookup.discardsIngress, TcpProtoSpec.discardsBroadcast, TcpProtoSpec.discardsSyn])).1
      obtain ⟨back, hrm_eq, hrm_back⟩ := hrm idx hidx_lt
      obtain ⟨⟨o1, back'⟩, hrm', htake'⟩ := bind_ok_inv htake; clear htake; rename' htake' => htake
      rw [hsClk_rows, hrm_eq] at hrm'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hrm')
      cases hrs_idx : rs[idx.val]?.join with
      | none =>
        rw [hrs_idx] at htake hrm_back
        simp only [uncurry_apply_pair] at htake
        rw [hrm_back, ← hsClk_rows] at htake
        exact from_looked (fast_none _ htake)
      | some row =>
        rw [hrs_idx] at htake hrm_back hrm_eq
        have hrs_some : rs[idx.val]? = some (some row) := by
          cases hq : rs[idx.val]? with
          | none => simp [hq] at hrs_idx
          | some o' =>
            rw [hq] at hrs_idx
            cases o' with
            | none => simp at hrs_idx
            | some r' => simp at hrs_idx; subst hrs_idx; rfl
        obtain ⟨⟨s1, b⟩, hsb, htake'⟩ := bind_ok_inv htake; clear htake; rename' htake' => htake
        obtain ⟨i15, hi15, htake'⟩ := bind_ok_inv htake; clear htake; rename' htake' => htake
        obtain ⟨⟨f, b1⟩, hfb1, htake'⟩ := bind_ok_inv htake; clear htake; rename' htake' => htake
        obtain ⟨⟨i16, b2⟩, hib2, htake'⟩ := bind_ok_inv htake; clear htake; rename' htake' => htake
        obtain ⟨b3, hb3, htake'⟩ := bind_ok_inv htake; clear htake; rename' htake' => htake
        have hs1_eq : s1 = row.incarnation.state ∧ (b = true → row.incarnation.state = .Established) := by
          cases hc : row.incarnation.state <;> rw [hc] at hsb <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hsb) <;> simp
        have hf_eq : f = row.incarnation.send.fin := by
          cases hc : row.incarnation.send.fin <;> rw [hc] at hfb1 <;> exact (Prod.mk.inj (ok_inj hfb1)).1.symm
        have hi16_eq : i16 = row.incarnation.idle := by
          cases hc : row.incarnation.idle <;> rw [hc] at hib2 <;> exact (Prod.mk.inj (ok_inj hib2)).1.symm
        have hrow_same : { row with incarnation.state := s1, incarnation.idle := i16, incarnation.send.fin := f } = row := by
          rw [hs1_eq.1, hf_eq, hi16_eq]
        rw [hrow_same] at htake
        rcases hite_cases htake with ⟨hfast_cond, htake⟩ | ⟨-, htake⟩
        swap
        · -- the guard turned the segment away: `take_predicted_state_ack` for the five states
          obtain ⟨b4, -, htake'⟩ := bind_ok_inv htake; clear htake; rename' htake' => htake
          rcases hite_cases htake with ⟨-, htake⟩ | ⟨-, htake⟩
          swap
          · rw [hrm_back, hsClk_eta] at htake; exact from_looked (fast_none _ htake)
          rw [hrm_back, hsClk_eta] at htake
          cases of with
          | none =>
            rcases TcpLayerTakePredictedStateAckDeclined.take_predicted_state_ack_declined mem sClk idx bytes _ sf htake
              with rfl | ⟨o', back', hmut', rfl⟩
            · exact from_looked (fast_none _ rfl)
            · rw [hsClk_rows, hrm_eq] at hmut'
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hmut')
              exact from_looked (fast_none sClk (by rw [hrm_back, hsClk_eta]))
          | some a =>
            have hmut' : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut sClk.rows idx =
                ok (some row, back) := by rw [hsClk_rows]; exact hrm_eq
            obtain ⟨hmax, hhl_cases, hhl_le_len, hsrc, hdst, hdo_eq, hsyn_false, ⟨os, hos⟩, sum_all, v,
                hholds_all, hv, hcase⟩ :=
              take_predicted_state_ack_some mem sClk sf idx bytes _ a network ends row back w0 seq_wire ack_wire
                w3 w4 i2 i4 i5 header_len h20 hw0 hi2 hseqw hackw hw3 hi4 hi5 hw4 hhlen hends hmut'
                (by rw [hsClk_rows]; exact hrm_back) (hendsAt row hrs_some) htake
            rcases hcase with ⟨hne0, rfl, rfl⟩ | ⟨heq0, rfl⟩
            · obtain ⟨e1, e2⟩ := fast_drop _ rfl
              have hdec_err := take_predicted_finish_bad network bytes header_len h20 hmax hhl_cases hhl_le_len
                hdo_eq sum_all v hholds_all hv hne0
              exact Or.inl ⟨.badChecksum, e1.symm, Or.inl e2.symm, decode_err_received _ _ _ hdec_err⟩
            · exact take_predicted_finish_good lw s s' rs count dgram network bytes now arrived idx
                sp dp ends header_len os hcnt1 hlen hrow1 hends admitted hdispAt h20 hmax hhl_cases hhl_le_len
                hsrc hdst hdo_eq hsyn_false hos sum_all v hholds_all hv heq0 (fast_row _ rfl)
        have hst_est : row.incarnation.state = .Established := by
          simp only [Bool.and_eq_true] at hfast_cond
          exact hs1_eq.2 hfast_cond.1.1.1.1.1.1.1.1.2
        have hlen_le_max : bytes.length ≤ row.tx_max_len.val := by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hfast_cond
          simpa [Slice.len_val, TcpLayerArrive.uscalar_le_iff] using hfast_cond.1.1.1.1.1.1.1.1.1
        obtain ⟨⟨ag, opt_ok, opt_sum, stamps⟩, hopt, htake'⟩ := bind_ok_inv htake; clear htake; rename' htake' => htake
        simp only [uncurry_apply_pair] at htake
        obtain ⟨hag, hopt3_fn⟩ := take_predicted_opt_4tuple bytes (UScalar.cast UScalarTy.Usize i4)
          row.incarnation.agreed _ ag opt_ok opt_sum stamps hopt
        have hrow_same2 : { row with
          incarnation.state := s1,
          incarnation.idle := i16,
          incarnation.agreed := ag,
          incarnation.send.fin := f } = row := by
          rw [hs1_eq.1, hf_eq, hi16_eq, hag]
        rw [hrow_same2] at htake
        rcases hite_cases htake with ⟨hopt_true, htake⟩ | ⟨-, htake⟩
        swap
        · rw [hrm_back, hsClk_eta] at htake; exact from_looked (fast_none _ htake)
        have hopt3 := hopt3_fn hopt_true
        obtain ⟨i19, hi19, htake'⟩ := bind_ok_inv htake; clear htake; rename' htake' => htake
        obtain ⟨i21, hi21, htake'⟩ := bind_ok_inv htake; clear htake; rename' htake' => htake
        obtain ⟨i23, hi23, htake'⟩ := bind_ok_inv htake; clear htake; rename' htake' => htake
        obtain ⟨i25, hi25, htake'⟩ := bind_ok_inv htake; clear htake; rename' htake' => htake
        obtain ⟨i27, hi27, htake'⟩ := bind_ok_inv htake; clear htake; rename' htake' => htake
        obtain ⟨hdr_total, hhdr_tot, htake'⟩ := bind_ok_inv htake; clear htake; rename' htake' => htake
        obtain ⟨text, htext, htake'⟩ := bind_ok_inv htake; clear htake; rename' htake' => htake
        have hmem_row : some row ∈ rs := List.mem_of_getElem? hrs_some
        obtain ⟨⟨pc, hpc, htxsum⟩, htxmax⟩ := hcache row hmem_row hst_est
        have hrow_ends : row.incarnation.ends = ends :=
          hendsAt row hrs_some (by rw [hst_est]; intro h; cases h) (by rw [hst_est]; intro h; cases h)
        rw [hrow_ends] at hpc htxsum htxmax
        rw [pseudo_const_flip network sp dp ends hends] at hpc
        rw [max_segment_len_flip network sp dp ends hends] at htxmax
        have hends_ports : ends.local_port = dp ∧ ends.remote_port = sp := by
          cases network <;> unfold ends_of at hends <;> obtain rfl := ok_inj hends <;> exact ⟨rfl, rfl⟩
        rw [hends_ports.1, hends_ports.2] at htxsum
        have hhdr_do : (do
            let i19 ← row.tx_base_sum + UScalar.cast UScalarTy.U64 (Slice.len bytes)
            let i21 ← i19 + core.convert.num.FromU64U32.from seq_wire
            let i23 ← i21 + core.convert.num.FromU64U32.from ack_wire
            let i25 ← i23 + core.convert.num.FromU64U32.from w3
            let i27 ← i25 + core.convert.num.FromU64U32.from w4
            i27 + opt_sum) = ok hdr_total := by
          simp only [hi19, hi21, hi23, hi25, hi27, hhdr_tot, bind_ok]
        obtain ⟨hmax, hhl_cases, hhl_le_len, hsrc, hdst, hdo_eq, hsyn_false, ⟨os, hos⟩, hhdr_holds⟩ :=
          take_predicted_decode_facts network bytes row.tx_base_sum row.tx_max_len pc w0 seq_wire ack_wire w3 w4
            i2 i4 i5 header_len opt_sum hdr_total stamps h20 hlen_le_max hpc htxmax hw0 hi2 hseqw hackw hw3
            hi4 hi5 hw4 hhlen hhdr_ok htxsum _ hopt3 hhdr_do
        have finish_bad := take_predicted_finish_bad network bytes header_len h20 hmax hhl_cases hhl_le_len hdo_eq
        have finish_good := take_predicted_finish_good lw s s' rs count dgram network bytes now arrived idx
          sp dp ends header_len os hcnt1 hlen hrow1 hends admitted hdispAt h20 hmax hhl_cases hhl_le_len hsrc hdst
          hdo_eq hsyn_false hos
        have htextv : text.val = bytes.length - header_len.val := by
          have := (TcpLayerArrive.sub_ok _ _ _ htext).2
          simpa [Slice.len_val] using this
        rcases hite_cases htake with ⟨htext_pos, htake⟩ | ⟨htext_le0, htake⟩
        · -- Fast path A: DATA (`text > 0`)
          have htext_gt0 : 0 < text.val := by simpa [TcpLayerArrive.uscalar_lt_iff] using htext_pos
          obtain ⟨i29, hi29, htake'⟩ := bind_ok_inv htake; clear htake; rename' htake' => htake
          obtain ⟨i30, hi30, htake'⟩ := bind_ok_inv htake; clear htake; rename' htake' => htake
          obtain ⟨i31, hi31, htake'⟩ := bind_ok_inv htake; clear htake; rename' htake' => htake
          obtain ⟨i33, hi33, htake'⟩ := bind_ok_inv htake; clear htake; rename' htake' => htake
          rcases hite_cases htake with ⟨hdata_cond, htake⟩ | ⟨-, htake⟩
          swap
          · rw [hrm_back, hsClk_eta] at htake; exact from_looked (fast_none _ htake)
          have htext_le_room : text.val ≤ i31.val := by
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hdata_cond
            have := (TcpLayerArrive.uscalar_le_iff _ _).mp hdata_cond.1.2
            rwa [TcpLayerArrive.cast_usize_u64] at this
          obtain ⟨st_buf, hst_buf, hst_cap⟩ : ∃ st_buf,
              mem.coreconvertAsRefSelf_BufferSliceU8Inst.as_ref row.recv_buffer.storage = ok st_buf ∧
              0 < st_buf.length := by
            unfold conn.Conn.room ring.Ring.room at hi31
            simp only [lift, bind_ok] at hi31
            obtain ⟨r_room, hrr, hi31⟩ := bind_ok_inv hi31
            obtain ⟨st_buf, hst_buf, hrr⟩ := bind_ok_inv hrr
            have hsub := (TcpLayerArrive.sub_ok _ _ _ hrr).2
            simp only [Slice.len_val] at hsub
            have hi31v : i31.val = r_room.val := by
              rw [← ok_inj hi31, TcpLayerArrive.cast_usize_u64]
            exact ⟨st_buf, hst_buf, by omega⟩
          obtain ⟨sum, hsum, htake'⟩ := bind_ok_inv htake; clear htake; rename' htake' => htake
          obtain ⟨s2, hs2, htake'⟩ := bind_ok_inv htake; clear htake; rename' htake' => htake
          obtain ⟨s2', hs2', hs2v, hs2l⟩ := ok_of_spec
            (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec { start := header_len }
              bytes hhl_le_len)
          rw [Slice.index_SliceIndexRangeFromUsizeSliceInst, hs2'] at hs2
          obtain rfl := ok_inj hs2
          simp only at hs2l
          obtain ⟨⟨r_buf, sum1⟩, hcopy, htake'⟩ := bind_ok_inv htake; clear htake; rename' htake' => htake
          have hmax_usize : 4294967295 ≤ Usize.max := by
            rw [Usize.max_def]; rcases System.Platform.numBits_eq with e | e <;> simp [Usize.numBits, e]
          have hmx65 : bytes.length ≤ 65535 := by
            have : TcpProtoSpec.maxSegmentLen (TcpSegmentRfc.netOf network) ≤ 65535 := by
              cases network <;> simp [TcpSegmentRfc.netOf, TcpProtoSpec.maxSegmentLen]
            omega
          obtain ⟨⟨st', hr_buf⟩, hsum1⟩ := copy_into_free_facts
            mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
            row.recv_buffer r_buf sum sum1 s2' st_buf hst_buf hst_cap
            (by rw [hs2l]; omega) (by rw [hs2l]; omega) hcopy
          have hholds_all : CodecMeaning.Holds sum1 (TcpSegmentRfc.pseudoBytes network bytes.length ++ bytes.val) := by
            have h1 := CodecMeaning.holds_foldl s2'.val _ _ (hhdr_holds sum hsum)
            rw [← hsum1, List.append_assoc, hs2v, List.take_append_drop] at h1
            exact h1
          obtain ⟨i32, hi32, htake'⟩ := bind_ok_inv htake; clear htake; rename' htake' => htake
          rcases hite_cases htake with ⟨hne0, htake⟩ | ⟨heq0, htake⟩
          · have hne0' : i32 ≠ 0#u16 := by simpa using hne0
            obtain ⟨e1, e2⟩ := fast_drop _ htake
            have hdec_err := finish_bad sum1 i32 hholds_all hi32 hne0'
            refine Or.inl ⟨.badChecksum, e1.symm, Or.inr ⟨idx, row, back, st', hidx_lt, hrs_some, hrm_eq, ?_⟩,
              decode_err_received _ _ _ hdec_err⟩
            rw [← e2, hr_buf, hs1_eq.1, hf_eq, hi16_eq, hag]
            rfl
          · have heq0' : i32 = 0#u16 := by by_contra h; exact heq0 (by simp [h])
            obtain ⟨_, _, htake'⟩ := bind_ok_inv htake; clear htake; rename' htake' => htake
            obtain ⟨_, _, htake'⟩ := bind_ok_inv htake; clear htake; rename' htake' => htake
            obtain ⟨_, _, htake'⟩ := bind_ok_inv htake; clear htake; rename' htake' => htake
            obtain ⟨_, _, htake'⟩ := bind_ok_inv htake; clear htake; rename' htake' => htake
            obtain ⟨_, _, htake'⟩ := bind_ok_inv htake; clear htake; rename' htake' => htake
            obtain ⟨_, _, htake'⟩ := bind_ok_inv htake; clear htake; rename' htake' => htake
            obtain ⟨_, _, htake'⟩ := bind_ok_inv htake; clear htake; rename' htake' => htake
            obtain ⟨_, _, htake'⟩ := bind_ok_inv htake; clear htake; rename' htake' => htake
            obtain ⟨_, _, htake'⟩ := bind_ok_inv htake; clear htake; rename' htake' => htake
            have harr : arrived = .Row idx := by
              rcases hite_cases htake with ⟨-, htake⟩ | ⟨-, htake⟩
              · exact fast_row _ htake
              · obtain ⟨_, _, htake'⟩ := bind_ok_inv htake; clear htake; rename' htake' => htake
                obtain ⟨⟨_, _⟩, _, htake'⟩ := bind_ok_inv htake; clear htake; rename' htake' => htake
                simp only [uncurry_apply_pair] at htake
                obtain ⟨⟨_, _⟩, _, htake'⟩ := bind_ok_inv htake; clear htake; rename' htake' => htake
                simp only [uncurry_apply_pair] at htake
                rcases hite_cases htake with ⟨-, htake⟩ | ⟨-, htake⟩ <;>
                  exact fast_row _ htake
            exact finish_good sum1 i32 hholds_all hi32 heq0' harr
        · -- Fast path B: PURE ACK (`text = 0`)
          have htext0 : text.val = 0 := by
            have := mt (TcpLayerArrive.uscalar_lt_iff 0#usize text).mpr htext_le0
            change ¬ 0 < text.val at this; omega
          have htake_all : bytes.val.take header_len.val = bytes.val :=
            List.take_of_length_le (by show bytes.length ≤ header_len.val; omega)
          obtain ⟨ack, hack, htake'⟩ := bind_ok_inv htake; clear htake; rename' htake' => htake
          rcases hite_cases htake with ⟨-, htake⟩ | ⟨-, htake⟩
          swap
          · rw [hrm_back, hsClk_eta] at htake; exact from_looked (fast_none _ htake)
          obtain ⟨i29, hi29, htake'⟩ := bind_ok_inv htake; clear htake; rename' htake' => htake
          obtain ⟨i30, hi30, htake'⟩ := bind_ok_inv htake; clear htake; rename' htake' => htake
          have hholds_all : CodecMeaning.Holds i29 (TcpSegmentRfc.pseudoBytes network bytes.length ++ bytes.val) := by
            have := hhdr_holds i29 hi29; rwa [htake_all] at this
          rcases hite_cases htake with ⟨hne0, htake⟩ | ⟨heq0, htake⟩
          · have hne0' : i30 ≠ 0#u16 := by simpa using hne0
            rw [hrm_back, hsClk_eta] at htake
            obtain ⟨e1, e2⟩ := fast_drop _ htake
            have hdec_err := finish_bad i29 i30 hholds_all hi30 hne0'
            exact Or.inl ⟨.badChecksum, e1.symm, Or.inl e2.symm, decode_err_received _ _ _ hdec_err⟩
          · have heq0' : i30 = 0#u16 := by by_contra h; exact heq0 (by simp [h])
            obtain ⟨_, _, htake'⟩ := bind_ok_inv htake; clear htake; rename' htake' => htake
            obtain ⟨_, _, htake'⟩ := bind_ok_inv htake; clear htake; rename' htake' => htake
            obtain ⟨_, _, htake'⟩ := bind_ok_inv htake; clear htake; rename' htake' => htake
            obtain ⟨_, _, htake'⟩ := bind_ok_inv htake; clear htake; rename' htake' => htake
            obtain ⟨_, _, htake'⟩ := bind_ok_inv htake; clear htake; rename' htake' => htake
            obtain ⟨_, _, htake'⟩ := bind_ok_inv htake; clear htake; rename' htake' => htake
            obtain ⟨_, _, htake'⟩ := bind_ok_inv htake; clear htake; rename' htake' => htake
            obtain ⟨_, _, htake'⟩ := bind_ok_inv htake; clear htake; rename' htake' => htake
            obtain ⟨⟨_, _⟩, _, htake'⟩ := bind_ok_inv htake; clear htake; rename' htake' => htake
            simp only [uncurry_apply_pair] at htake
            obtain ⟨⟨_, _⟩, _, htake'⟩ := bind_ok_inv htake; clear htake; rename' htake' => htake
            simp only [uncurry_apply_pair] at htake
            have harr : arrived = .Row idx := by
              rcases hite_cases htake with ⟨-, htake⟩ | ⟨-, htake⟩ <;>
                exact fast_row _ htake
            exact finish_good i29 i30 hholds_all hi30 heq0' harr

/-! ## Layer egress pipeline for queued resets (`wake`, `prepare`, `emit`) -/

/-- The `Layer` trait's `wake`, `prepare`, and `emit` on a host with a queued
control segment (`owed_len > 0`) and no Timestamps on it: `wake` returns
`0#u64` (immediate), `prepare` returns a TCP datagram header (`protocol =
6#u8`) of the item's length (20 octets for a reset, 24 for a cookie
<SYN,ACK> with its MSS option), and `emit` writes octets that encode a
segment `r`: the reset `TcpProtoSpec.RstFormOk` prescribes for `s_in` (RFC
9293 §3.5.2) when the item is the reset `arrive.reset_for` built, and the
cookie <SYN,ACK> for the <SYN> `s_in` (RFC 4987 §3.6) when the item is one. -/
theorem prepare_emit_reset_rfc {mem : memory.Memory M Bf Rn Rw Ow}
    (lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_OwedSliceOwedInst
      mem.coreconvertAsMutSelf_OwedSliceOwedInst)
    (s : Tcp M Bf Rn Rw Ow) (now : U64) (out : Slice U8)
    (sg : arrive.Seg) (s_in : TcpProtoSpec.Segment) (rep : arrive.Reply)
    (hstart : s.owed_start.val < (lw.view s.owed).length)
    (hlen : s.owed_len.val ≤ (lw.view s.owed).length)
    (hpos : 0 < s.owed_len.val) (hdef : s.deferred_mask = 0#u8)
    (hout : out.length =
      if ((lw.view s.owed).val[s.owed_start.val]'hstart).syn_mss = 0#u16 then 20 else 24)
    (hts : ((lw.view s.owed).val[s.owed_start.val]'hstart).ts_present = false)
    (hseq : s_in.header.seq = UInt32.ofNat sg.seq.val)
    (hack : s_in.header.ack = UInt32.ofNat sg.ack.val)
    (hf : s_in.header.flags = TcpProtoSpec.Flags.ofNat sg.flags.val)
    (ht : sg.text.val = s_in.data.length) (hlt : sg.text.val < 4294967296)
    (hrst : s_in.header.flags.rst = false)
    (hrep : arrive.reset_for sg = ok rep)
    (hports :
      let o := (lw.view s.owed).val[s.owed_start.val]'hstart
      UInt16.ofNat o.ends.local_port.val = s_in.header.dstPort ∧
      UInt16.ofNat o.ends.remote_port.val = s_in.header.srcPort) :
    Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake mem s = ok 0#u64 ∧
    ∃ (hdr : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
      (s1 : Tcp M Bf Rn Rw Ow),
      Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem s now =
        ok (some hdr, s1) ∧
      hdr.len.val =
        (if ((lw.view s.owed).val[s.owed_start.val]'hstart).syn_mss = 0#u16 then 20 else 24) ∧
      hdr.requested.protocol = 6#u8 ∧
      hdr.least = 0#usize ∧
      ∃ (s2 : Tcp M Bf Rn Rw Ow) (out' : Slice U8) (r : TcpProtoSpec.Segment),
        Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit mem s1 now out =
          ok (s2, out') ∧
        s2.prepared = .Nothing ∧
        TcpProtoSpec.Encodes net⟦((lw.view s.owed).val[s.owed_start.val]'hstart).ends.network⟧ r
          ⟪out'.val⟫ ∧
        let o := (lw.view s.owed).val[s.owed_start.val]'hstart
        ((match (generalizing := false) rep with
          | .None => False
          | .Advise => False
          | .Reset q => o.seq = q ∧ o.ack = 0#u32 ∧ o.flags = arrive.RST
          | .ResetAck a => o.seq = 0#u32 ∧ o.ack = a ∧ o.flags = (arrive.RST ||| arrive.ACK)) →
          TcpProtoSpec.RstFormOk s_in r) ∧
        (o.flags = (arrive.SYN ||| arrive.ACK) → o.ack = core.num.U32.wrapping_add sg.seq 1#u32 →
          o.syn_mss ≠ 0#u16 →
          r.header.srcPort = s_in.header.dstPort ∧ r.header.dstPort = s_in.header.srcPort ∧
          r.header.seq = UInt32.ofNat o.seq.val ∧ r.header.ack = s_in.header.seq + 1 ∧
          r.header.flags = TcpProtoSpec.Cookie.synAckOnly ∧ r.header.window = 0 ∧
          r.options = [TcpProtoSpec.TcpOption.mss (UInt16.ofNat o.syn_mss.val)] ∧
          0 < (UInt16.ofNat o.syn_mss.val).toNat ∧ r.data = []) := by
  have hpos_u : s.owed_len > 0#usize := hpos
  have hm0 : (0#u8 &&& DEFERRED_OWED) = 0#u8 := by rewrite [DEFERRED_OWED_eq]; decide
  refine ⟨?_, ?_⟩
  · unfold Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake Tcp.earliest
    simp only [hpos_u, hdef, hm0, lift, bind_ok, decide_true, Bool.true_and, ↓reduceIte]
  · obtain ⟨o, ho, hov⟩ := ok_of_spec (Slice.index_usize_spec (lw.view s.owed) s.owed_start hstart)
    obtain ⟨ip, hip⟩ := TcpLayerHost.send_of_owed_ok o (TcpEffect.wireLen o)
    have hproto : ip.protocol = 6#u8 := by
      unfold send_of_owed send_of_with at hip
      obtain ⟨p, hp⟩ := TcpLayerHost.length_ok (TcpEffect.wireLen o)
      cases hn : o.ends.network with
      | V4 _ _ =>
        rw [hn] at hip
        simp only [TcpLayerHost.addresses_of_v4, hp, bind_ok] at hip
        rw [← ok_inj hip]
        simp [PROTOCOL_eq]
      | V6 _ _ =>
        rw [hn] at hip
        simp only [TcpLayerHost.addresses_of_v6, hp, bind_ok] at hip
        rw [← ok_inj hip]
        simp [PROTOCOL_eq]
    have hots : o.ts_present = false := by rw [hov]; exact hts
    let s1 : Tcp M Bf Rn Rw Ow :=
      { s with prepared := .Reset, clock := TcpLayerStepClock.effNow s now }
    have hclen : Tcp.choose_len mem s now =
        ok (some (TcpEffect.wireLen o), s1) := by
      unfold Tcp.choose_len
      simp only [TcpLayerStepClock.clock_at_eq, bind_ok, TcpLayerStepClock.step_clock_eq,
        TcpLayerStepClock.stepped_clockAt, TcpLayerStepClock.effNow_clockAt, TcpLayerStepClock.stepped_eq]
      simp only [hpos_u, hdef, hm0, lw.as_ref, ho, hots, lift, bind_ok, decide_true,
        Bool.true_or, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, uncurry_apply_pair, s1,
        TcpLayerStepClock.stepped_eq, TcpEffect.owed_wire_len_eq]
    have hprep : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem s now =
        ok (some { len := TcpEffect.wireLen o, requested := ip, least := 0#usize }, s1) := by
      unfold Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
      rw [hclen, bind_ok]
      simp [s1, lw.as_ref, ho, hip, TcpLayerStepClock.stepped_eq]
    have hlenv : (TcpEffect.wireLen o).val =
        (if ((lw.view s.owed).val[s.owed_start.val]'hstart).syn_mss = 0#u16 then 20 else 24) := by
      rw [TcpEffect.wireLen_val, hots, hov]
      by_cases m : ((lw.view s.owed).val[s.owed_start.val]'hstart).syn_mss = 0#u16 <;> simp [m]
    obtain ⟨s2, out', r, hwr, henc, hrst_ok, hcookie⟩ := TcpLayerDispatch.write_reset_rfc lw s1 out sg s_in rep
      hstart hlen hpos hout hts hseq hack hf ht hlt hrst hrep hports
    have hreached : Machines.callTime now ≤ s1.clock.val := by
      show Machines.callTime now ≤ (TcpLayerStepClock.effNow s now).val
      rw [TcpLayerStepClock.effNow_val]
      exact Nat.le_max_left _ _
    have hemit : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit mem s1 now out =
        ok ({ s2 with prepared := .Nothing }, out') := by
      unfold Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit Tcp.write_chosen
      rw [TcpLayerStepClock.step_clock_of_le mem s1 now hreached]
      simp [s1, hwr]
    exact ⟨_, s1, hprep, hlenv, hproto, rfl, { s2 with prepared := .Nothing }, out', r, hemit, rfl,
      henc, hrst_ok, hcookie⟩

#print axioms take_dispatch_rfc
#print axioms prepare_emit_reset_rfc

end TcpLayerCalls

namespace TcpLayerTopDataGeneralGoHost

open TcpProtoSpec

/-- The segment `decode_received_rfc_with_options` names for octets that
`decode_received` accepts as `decoded`: the arrival's segment at the host
step. -/
noncomputable def takeSeg {netR : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded}
    (hdec : fictionet_proto_tcp.segment.decode_received netR bytes = ok (.Ok decoded)) :
    Segment :=
  Classical.choose (TcpLayerCalls.decode_received_rfc_with_options netR bytes _ hdec)

/-- The octets are accepted as `takeSeg hdec`, whose options are the decoded
ones. -/
theorem takeSeg_spec {netR : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded}
    (hdec : fictionet_proto_tcp.segment.decode_received netR bytes = ok (.Ok decoded)) :
    Received (TcpSegmentRfc.netOf netR) (bytes.val.map (fun b : U8 => UInt8.ofNat b.val)) (.accept (takeSeg hdec)) ∧
      TcpSegmentRfc.Rep decoded.options (takeSeg hdec).options := by
  have h := Classical.choose_spec (TcpLayerCalls.decode_received_rfc_with_options netR bytes _ hdec)
  refine ⟨?_, h.2.2⟩
  have h1 := h.1
  revert h1
  cases netR <;> exact id

#print axioms takeSeg_spec

end TcpLayerTopDataGeneralGoHost
