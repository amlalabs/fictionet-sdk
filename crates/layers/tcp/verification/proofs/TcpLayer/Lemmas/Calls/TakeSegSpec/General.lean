import TcpLayer.Lemmas.Calls.TakeSegSpec.Decode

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

theorem take_general_dispatch_core {mtu : U32} {mem : memory.Memory M Bf Rn Rw Ow}
    (lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_OwedSliceOwedInst
      mem.coreconvertAsMutSelf_OwedSliceOwedInst)
    (rowsLawful : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (bufLawful : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst)
    (s s' : Tcp M Bf Rn Rw Ow) (rs : List (Option (conn.Conn Bf Rn))) (count : Usize)
    (dgram : fictionet_interface_datagrams.Datagram (Slice U8))
    (network : fictionet_proto_tcp.segment.Network) (specNet : TcpProtoSpec.Network)
    (bytes : Slice U8) (syns : Syns) (traffic : U8) (now : U64) (arrived : Arrived)
    (hsn : specNet = net⟦network⟧)
    (hcnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count)
    (hlen : count.val = rs.length)
    (hrow : ∀ i : Usize, i.val < rs.length →
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok (rs[i.val]?.join))
    (admitted : UnicastDestination dgram network)
    (hsyns : syns_of dgram = ok syns)
    (htake : TcpEffect.takeGeneral mem s network bytes syns traffic now mtu = ok (arrived, s')) :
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
            handoffTo(mem, sClk, rs, network, bytes, TcpLayerStepClock.effNow s now, mtu, pair, arr, idx)))) := by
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
               decoded.fields.destination_port sg decoded.options.mss mtu = ok (offers, some listener)) ∨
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

theorem take_predicted_from_general {mtu : U32} {mem : memory.Memory M Bf Rn Rw Ow}
    (lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_OwedSliceOwedInst
      mem.coreconvertAsMutSelf_OwedSliceOwedInst)
    (rowsLawful : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (bufLawful : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst)
    (s s' : Tcp M Bf Rn Rw Ow) (rs : List (Option (conn.Conn Bf Rn))) (count : Usize)
    (dgram : fictionet_interface_datagrams.Datagram (Slice U8))
    (network : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns) (traffic : U8) (now : U64)
    (arrived : Arrived)
    (hcnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count)
    (hlen : count.val = rs.length)
    (hrow : ∀ i : Usize, i.val < rs.length →
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok (rs[i.val]?.join))
    (admitted : UnicastDestination dgram network)
    (hsyns : syns_of dgram = ok syns)
    (hg : TcpEffect.takeGeneral mem (TcpLayerStepClock.stepped s now)
      network bytes syns traffic (TcpLayerStepClock.effNow s now) mtu = ok (arrived, s')) :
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
            handoffTo(mem, sClk, rs, network, bytes, TcpLayerStepClock.effNow s now, mtu, pair, arr, idx)))) := by
  have htg_clk : TcpEffect.takeGeneral mem (TcpLayerStepClock.stepped s now)
      network bytes syns traffic (TcpLayerStepClock.effNow s now) mtu =
      TcpEffect.takeGeneral mem s network bytes syns traffic now mtu := by
    rw [TcpLayerStepClock.stepped_eq]
    exact (TcpLayerTakeGeneral.take_general_step mem s network bytes syns traffic now).symm
  rw [htg_clk] at hg
  cases network with
  | V4 ns nd =>
    rcases take_general_dispatch_core lw rowsLawful bufLawful s s' rs count dgram (.V4 ns nd) _ bytes syns traffic now arrived
        rfl hcnt hlen hrow admitted hsyns hg with ⟨e, h1, h2, h3⟩ | hres
    · exact Or.inl ⟨e, h1, Or.inl h2, h3⟩
    · exact Or.inr hres
  | V6 ns nd =>
    rcases take_general_dispatch_core lw rowsLawful bufLawful s s' rs count dgram (.V6 ns nd) _ bytes syns traffic now arrived
        rfl hcnt hlen hrow admitted hsyns hg with ⟨e, h1, h2, h3⟩ | hres
    · exact Or.inl ⟨e, h1, Or.inl h2, h3⟩
    · exact Or.inr hres

/-- A segment whose control bits are ACK alone, among SYN, RST, FIN, URG,
ECE, CWR and ACK, carries no SYN. -/
theorem syn_clear_of_ack_only (f : U8)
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
theorem looked_found_dispatch {mtu : U32} {mem : memory.Memory M Bf Rn Rw Ow}
    (lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_OwedSliceOwedInst
      mem.coreconvertAsMutSelf_OwedSliceOwedInst)
    (rowsLawful : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (bufLawful : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst)
    (s s' : Tcp M Bf Rn Rw Ow) (rs : List (Option (conn.Conn Bf Rn)))
    (dgram : fictionet_interface_datagrams.Datagram (Slice U8))
    (network : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns) (traffic : U8) (now : U64)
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
      network bytes syns traffic (TcpLayerStepClock.effNow s now) mtu (.Found at_) = ok (arrived, s')) :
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
            handoffTo(mem, sClk, rs, network, bytes, TcpLayerStepClock.effNow s now, mtu, pair, arr, idx)))) := by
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
        d.options.mss mtu = ok (offers, some listener) → False := by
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

theorem take_predicted_finish_bad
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

theorem take_predicted_finish_good {mtu : U32} {mem : memory.Memory M Bf Rn Rw Ow}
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
            handoffTo(mem, sClk, rs, network, bytes, TcpLayerStepClock.effNow s now, mtu, pair, arr, idx)))) := by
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

end TakeSegSpecInternal

end TcpLayerCalls
