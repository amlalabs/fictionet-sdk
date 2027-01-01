import TcpLayer.Lemmas.Calls.TakeSegSpec.General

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


variable {M Bf Rn Rw Ow : Type}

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

local notation "handoffTo(" mem ", " s ", " rs ", " network ", " bytes ", " now ", " mtu
    ", " pair ", " arr ", " idx ")" =>
  (∃ origin : Usize, ∃ afterTick decoded segment offers,
    dispatchAt(rs, pair, arr, origin) ∧
    fictionet_proto_tcp.segment.decode_received network bytes = ok (.Ok decoded) ∧
    arrive.seg_of decoded (Slice.len bytes) = ok segment ∧
    Tcp.find_for mem s network decoded.fields.source_port
      decoded.fields.destination_port = ok (some origin) ∧
    Tcp.tick_row_for_take mem s origin now = ok (false, afterTick) ∧
    Tcp.time_wait_handoff mem afterTick origin network decoded.fields.source_port
      decoded.fields.destination_port segment decoded.options.mss mtu =
        ok (offers, some idx))


namespace TakeSegSpecInternal

theorem take_dispatch_rfc {mem : memory.Memory M Bf Rn Rw Ow}
    (lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_OwedSliceOwedInst
      mem.coreconvertAsMutSelf_OwedSliceOwedInst)
    (rowsLawful : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (bufLawful : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst)
    (s s' : Tcp M Bf Rn Rw Ow) (rs : List (Option (conn.Conn Bf Rn))) (count : Usize)
    (dgram : fictionet_interface_datagrams.Datagram (Slice U8))
    (network : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns) (traffic : U8) (now : U64)
    (mtu : U32) (arrived : Arrived)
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
    (hstored : ∀ r, some r ∈ rs → r.incarnation.state = .Established →
      ∃ octets, mem.coreconvertAsRefSelf_BufferSliceU8Inst.as_ref r.recv_buffer.storage = ok octets ∧
        octets.length = r.recv_buffer.size.val)
    (admitted : ((match dgram.delivery with | .Unicast => false | _ => true) ||
      (match network with
        | .V4 src dst => TcpProtoSpec.Network.ipv4 dst.bv src.bv
        | .V6 src dst => TcpProtoSpec.Network.ipv6 dst.bv src.bv).localGroup) = false)
    (hsyns : syns_of dgram = ok syns)
    (htake : Tcp.take mem s network bytes syns traffic now mtu = ok (arrived, s')) :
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
            handoffTo(mem, sClk, rs, network, bytes, nowClk, mtu, pair, arr, idx)))) := by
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
  have from_general : TcpEffect.takeGeneral mem sClk network bytes syns traffic
      (TcpLayerStepClock.effNow s now) mtu = ok (arrived, s') → _ :=
    take_predicted_from_general lw rowsLawful bufLawful s s' rs count dgram network bytes syns traffic now arrived hcnt
        hlen hrow admitted hsyns
  rw [TcpEffect.Tcp.take_eq] at htake
  rw [hsc, bind_ok] at htake
  dsimp only at htake
  have hite_cases : ∀ {α : Type} {p : Prop} [Decidable p] {a b : Result α} {r : α},
      (if p then a else b) = ok r → (p ∧ a = ok r) ∨ (¬ p ∧ b = ok r) := by
    intro α p _ a b r h
    by_cases hp : p
    · left; exact ⟨hp, by rwa [ite_eq_left_iff.mpr (fun hn => absurd hp hn)] at h⟩
    · right; exact ⟨hp, by rwa [ite_eq_right_iff.mpr (fun hp' => absurd hp' hp)] at h⟩
  have unlooked : TcpEffect.takeGeneral mem sClk network bytes syns traffic (TcpLayerStepClock.effNow s now) mtu =
      Tcp.take_general_looked mem sClk network bytes syns traffic (TcpLayerStepClock.effNow s now) mtu
        .Unlooked :=
    (TcpLayerTakeGeneralLooked.general_unlooked mem sClk _ network bytes syns traffic
      (TcpLayerStepClock.stepped_clock s now)).symm
  rcases hite_cases htake with ⟨hge20, htake⟩ | ⟨-, htake⟩
  swap
  · exact from_general (unlooked.trans htake)
  have h20 : 20 ≤ bytes.length := by
    simpa [Slice.len_val, TcpLayerArrive.uscalar_le_iff] using (Bool.and_eq_true_iff.mp hge20).2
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
        TcpEffect.takeGeneral mem sClk network bytes syns traffic (TcpLayerStepClock.effNow s now) mtu =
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
              Tcp.take_general_looked mem st0 network bytes syns traffic (TcpLayerStepClock.effNow s now)
                mtu (.Found idx) = ok (arrived, s')) ∧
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
            syns traffic _ mtu (fun d hd => ?_)).symm.trans htake))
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
      have from_looked := looked_found_dispatch (mtu := mtu) lw rowsLawful bufLawful s s' rs dgram network bytes syns traffic now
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
            · exact take_predicted_finish_good (mtu := mtu) lw s s' rs count dgram network bytes now arrived idx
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
        have finish_good := take_predicted_finish_good (mtu := mtu) lw s s' rs count dgram network bytes now arrived idx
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
            obtain ⟨r_room, hrr, hi31⟩ := bind_ok_inv hi31
            obtain ⟨st_buf, hst_buf, hsized⟩ := hstored row hmem_row hst_est
            have hsub := (TcpLayerArrive.sub_ok _ _ _ hrr).2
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

end TakeSegSpecInternal

end TcpLayerCalls
