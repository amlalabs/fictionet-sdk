import FictionetLayerTcp
import TcpSerialEquivalence
import TcpSegment
import StorageLaws
import TcpProtoSpec.Cubic
import FictionetInterfaceDatagrams.Groups.DatagramSharedASliceU8_addresses
import LayerRfc
import AddressOctets
import RfcFormTcpHost
import RfcFormTcpHost.Facts4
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
import TcpSegmentRfc.Constants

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
  | user.CallError.ConnectionReset => TcpProtoSpec.CallError.connectionReset
  | user.CallError.ConnectionRefused => TcpProtoSpec.CallError.connectionRefused
  | user.CallError.ConnectionTimedOut => TcpProtoSpec.CallError.connectionTimedOut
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
       ((match (generalizing := false) fictionet_interface_datagrams.Datagram.delivery d with | .Unicast => false | _ => true)) ||
       TcpProtoSpec.Network.localGroup (match (generalizing := false) n with
         | fictionet_proto_tcp.segment.Network.V4 src dst =>
           TcpProtoSpec.Network.ipv4 (UScalar.bv dst) (UScalar.bv src)
         | fictionet_proto_tcp.segment.Network.V6 src dst =>
           TcpProtoSpec.Network.ipv6 (UScalar.bv dst) (UScalar.bv src)),
     sourceValid :=
       (match (generalizing := false) fictionet_interface_datagrams.Datagram.source_class d with | .Broadcast | .Anycast => false | _ => true) &&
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


namespace TakeSegSpecInternal

/-- The destination admission shared by the ordinary and predicted receive paths. -/
def UnicastDestination (d : fictionet_interface_datagrams.Datagram (Slice U8))
    (network : fictionet_proto_tcp.segment.Network) : Prop :=
  ((match d.delivery with | .Unicast => false | _ => true) ||
    (match network with
      | .V4 src dst => TcpProtoSpec.Network.ipv4 dst.bv src.bv
      | .V6 src dst => TcpProtoSpec.Network.ipv6 dst.bv src.bv).localGroup) = false

theorem ingress_of_unicast (d : fictionet_interface_datagrams.Datagram (Slice U8))
    (network : fictionet_proto_tcp.segment.Network) (seg : TcpProtoSpec.Segment)
    (admitted : UnicastDestination d network) :
    TcpProtoSpec.Lookup.discardsIngress inArrival(d, network, seg) =
      TcpProtoSpec.discardsSyn inArrival(d, network, seg) := by
  unfold TcpProtoSpec.Lookup.discardsIngress TcpProtoSpec.discardsBroadcast
  have hg : (inArrival(d, network, seg)).broadcastDestination = false := admitted
  rw [hg, Bool.false_or]


end TakeSegSpecInternal

open TakeSegSpecInternal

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
      have : bytes.length < 20 := by simpa [fictionet_proto_tcp.segment.FIXED_LEN_eq, Slice.len_val] using h20
      omega
    exact hlt20
  · simp only [h20, ↓reduceIte] at hdec
    have hge20 : 20 ≤ bytes.length := by
      have : ¬ bytes.length < 20 := by simpa [fictionet_proto_tcp.segment.FIXED_LEN_eq, Slice.len_val] using h20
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
              simp [fictionet_proto_tcp.segment.FIXED_LEN_eq, TcpProtoSpec.fixedHeaderLen]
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
        have : ¬ bytes.length < 20 := by simpa [fictionet_proto_tcp.segment.FIXED_LEN_eq, Slice.len_val] using h20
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
                simp [fictionet_proto_tcp.segment.FIXED_LEN_eq]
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


namespace TakeSegSpecInternal

theorem syn_ignored_clean (dgram : fictionet_interface_datagrams.Datagram (Slice U8))
    (network : fictionet_proto_tcp.segment.Network) (f : U8) (seg : TcpProtoSpec.Segment)
    (hf : seg.header.flags = TcpProtoSpec.Flags.ofNat f.val) :
    ∃ syns, syns_of dgram = ok syns ∧
      syn_ignored f syns network = ok (TcpProtoSpec.discardsSyn inArrival(dgram, network, seg)) := by
  cases network with
  | V4 ns nd => exact TcpLayerHost.syn_ignored_rfc dgram (.V4 ns nd) f seg hf
  | V6 ns nd => exact TcpLayerHost.syn_ignored_rfc dgram (.V6 ns nd) f seg hf


end TakeSegSpecInternal

end TcpLayerCalls
