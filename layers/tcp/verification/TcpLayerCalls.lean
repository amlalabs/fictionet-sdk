import TcpLayerDispatch
import TcpLayerUser
import TcpLayerSynSent
import TcpLayerCongestion
import TcpLayerSegmentOut
import TcpLayerTopCloseSpec

/-! # Host-level TCP API, ingress dispatch, and egress reset pipeline against `rfc/tcp`

Composes the per-function TCP proofs (`TcpLayerUser`, `TcpLayerHost`,
`TcpLayerDispatch`, `TcpSegmentRfc`, `TcpLayerQueue`) over the whole host `Tcp`:

* `call_rfc`: `Tcp.call` refuses missing rows and stale handles (wrong
  `generation`) with `Called.Gone ConnectionDoesNotExist` (RFC 9293 §3.10,
  MUST-41), meets `TcpProtoSpec.RefusedOk` on refused SEND/CLOSE/ABORT calls,
  and meets `TcpProtoSpec.SendAfterCloseOk` on accepted SEND calls.
* `connect_rfc`: `Tcp.connect` refuses missing rows with `InsufficientResources`,
  meets `TcpProtoSpec.RefusedOk`, and rejects remote broadcast/multicast
  addresses (MUST-46, `Network.remoteGroup`).
* `listen_call_rfc`: `Tcp.listen` refuses missing rows with
  `InsufficientResources` and meets `TcpProtoSpec.RefusedOk`.
* `take_dispatch_rfc`: the whole-host ingress `Tcp.take` composes queue
  backpressure (`Untaken`), wire decoding (`Received ... (.drop e)`),
  MUST-57/63 SYN discard (`Lookup.Dispatch ... .ignored`), and TCB / listener /
  CLOSED lookup (`Lookup.Dispatch`).
* `prepare_emit_reset_rfc`: the `Layer` trait's `wake`, `prepare`, and `emit`
  on a host with a queued reset wake immediately (`0#u64`), prepare a 20-byte
  TCP datagram (`protocol = 6`), and emit an encoded segment meeting
  `TcpProtoSpec.RstFormOk` (RFC 9293 §3.5.2). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option quotPrecheck false

namespace TcpLayerCalls

open TcpLayerArrive (bind_ok_inv ok_inj)
open TcpLayerAcceptable (ok_of_spec)

/-! ## Notations into `rfc/tcp` (no package definitions in statements) -/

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

/-! ## Host user calls (`Tcp.call`, `Tcp.connect`, `Tcp.listen`) -/

/-- Host-level `Tcp.call` against `rfc/tcp` (`RefusedOk`, `SendAfterCloseOk`,
and RFC 9293 §3.10 / MUST-41 `ConnectionDoesNotExist` on missing or stale
handles). -/
theorem call_rfc {M Bf Rn Rw Ow Msg : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    (s s' : Tcp M Bf Rn Rw Ow) (now : U64) (nm : Name)
    (call : fictionet_interface_streams.Call SendParams)
    (ans : fictionet_interface_streams.Called (fictionet_interface_streams.Call SendParams) user.CallError)
    (net : TcpProtoSpec.Network) (a : TcpProtoSpec.Agreed)
    (tr : List (TcpProtoSpec.Entry Msg)) (t : Nat)
    (data : TcpProtoSpec.Bytes)
    (o : Option (conn.Conn Bf Rn)) (back : Option (conn.Conn Bf Rn) → Rw)
    (hmut : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows nm.row = ok (o, back))
    (hcall : Tcp.call mem s now nm call = ok (ans, s')) :
    (o = none → ans = .Gone .ConnectionDoesNotExist) ∧
    (∀ r, o = some r → r.generation ≠ nm.generation → ans = .Gone .ConnectionDoesNotExist) ∧
    (∀ r, o = some r → r.generation = nm.generation →
      TcpProtoSpec.RefusedOk net a tr →
      (r.incarnation.state = .Closed → ¬ (LIVE a tr)) →
      (r.incarnation.state = .Listen → TcpProtoSpec.listening tr = true) →
      (r.incarnation.state ≠ .Closed → r.incarnation.state ≠ .Listen → LIVE a tr ∧ TcpProtoSpec.listening tr = false) →
      (r.incarnation.send.fin ≠ .None → List.any tr TcpProtoSpec.Entry.closeCall = true) →
      (r.incarnation.send.fin ≠ .None → r.incarnation.state ≠ .Closed ∧ r.incarnation.state ≠ .Listen) →
      (r.incarnation.state = .FinWait1 ∨ r.incarnation.state = .FinWait2 ∨ r.incarnation.state = .Closing ∨
        r.incarnation.state = .LastAck ∨ r.incarnation.state = .TimeWait → r.incarnation.send.fin ≠ .None) →
      (List.any tr TcpProtoSpec.Entry.closeCall = true → r.incarnation.send.fin ≠ .None) →
      (match (generalizing := false) call with
       | .Send _ _ =>
           (∀ e, ans = .Refused e →
             TcpProtoSpec.RefusedOk net a
               (tr ++ [TcpProtoSpec.Entry.refused t (TcpProtoSpec.UserCall.send data false true) (RFCERR e)])) ∧
           (ans = .Taken → TcpProtoSpec.SendAfterCloseOk tr →
             TcpProtoSpec.SendAfterCloseOk
               (tr ++ [TcpProtoSpec.Entry.user t (TcpProtoSpec.UserCall.send data false true)]))
       | .Close =>
           ∀ e, ans = .Refused e →
             TcpProtoSpec.RefusedOk net a
               (tr ++ [TcpProtoSpec.Entry.refused t TcpProtoSpec.UserCall.close (RFCERR e)])
       | .Abort =>
           ∀ e, ans = .Refused e →
             TcpProtoSpec.RefusedOk net a
               (tr ++ [TcpProtoSpec.Entry.refused t TcpProtoSpec.UserCall.abort (RFCERR e)])
       | .Receive _ => True)) := by
  unfold Tcp.call at hcall
  obtain ⟨⟨now1, s1⟩, hsc, hcall⟩ := bind_ok_inv hcall
  have hs1_rows : s1.rows = s.rows := by
    unfold Tcp.step_clock at hsc
    split at hsc <;> (have := (Prod.mk.inj (ok_inj hsc)).2; subst this; rfl)
  obtain ⟨⟨o', back'⟩, hmut', hcall⟩ := bind_ok_inv hcall
  rw [hs1_rows, hmut] at hmut'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hmut')
  simp only [uncurry_apply_pair] at hcall
  refine ⟨?_, ?_, ?_⟩
  · intro ho
    subst ho
    exact (Prod.mk.inj (ok_inj hcall)).1.symm
  · intro r ho hne
    subst ho
    have hb : (r.generation != nm.generation) = true := by simp [hne]
    simp only [hb, ↓reduceIte] at hcall
    exact (Prod.mk.inj (ok_inj hcall)).1.symm
  · intro r ho heq prior closedR listenR heldR finR finHeld afterFin closeR
    subst ho
    have hb : (r.generation != nm.generation) = false := by simp [heq]
    simp only [hb, Bool.false_eq_true, ↓reduceIte] at hcall
    obtain ⟨i, _, hcall⟩ := bind_ok_inv hcall
    obtain ⟨⟨row1, done1⟩, hstep, hcall⟩ := bind_ok_inv hcall
    obtain ⟨_, _, hcall⟩ := bind_ok_inv hcall
    have hcalls := TcpLayerUser.calls_rfc r net a tr t prior closedR listenR heldR finR finHeld afterFin data none
    cases call with
    | Send count urg =>
      simp only [lift, bind_ok] at hstep
      obtain ⟨⟨done2, row2⟩, hsw, hstep⟩ := bind_ok_inv hstep
      obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj hstep)
      subst e1 e2
      unfold user.Conn.send_written_urgent at hsw
      have hsr_eq : user.Conn.send_refusal { r with now := i } = user.Conn.send_refusal r := by
        unfold user.Conn.send_refusal; rfl
      rw [hsr_eq] at hsw
      obtain ⟨opt, hopt, hsw⟩ := bind_ok_inv hsw
      constructor
      · intro e hans
        cases hdone : done2 with
        | Ok _ =>
          rw [hdone] at hcall
          exact absurd ((Prod.mk.inj (ok_inj hcall)).1.trans hans) (by simp)
        | Err e' =>
          rw [hdone] at hcall
          have ee : e' = e := by
            have := (Prod.mk.inj (ok_inj hcall)).1.trans hans
            injection this
          subst ee
          cases opt with
          | none =>
            obtain ⟨rm, _, hsw⟩ := bind_ok_inv hsw
            split at hsw
            · have he' := (Prod.mk.inj (ok_inj hsw)).1
              rw [hdone] at he'
              injection he' with he''
              subst he''
              unfold TcpProtoSpec.RefusedOk
              rw [TcpLayerUser.forall_snoc]
              refine ⟨prior, ?_⟩
              have hfin : r.incarnation.send.fin = .None := by
                cases hf : r.send.fin <;> simp_all [user.Conn.send_refusal]
              have hst1 : r.incarnation.state ≠ .Closed := by
                intro hc; unfold user.Conn.send_refusal at hopt; rw [hfin, hc] at hopt; simp at hopt
              have hst2 : r.incarnation.state ≠ .Listen := by
                intro hl; unfold user.Conn.send_refusal at hopt; rw [hfin, hl] at hopt; simp at hopt
              have hlive := heldR hst1 hst2
              have hncl : ¬ (List.any tr TcpProtoSpec.Entry.closeCall = true) :=
                fun hc => closeR hc hfin
              exact ⟨hlive.1, hncl, hlive.2⟩
            · obtain ⟨_, _, hsw⟩ := bind_ok_inv hsw
              split at hsw
              · simp only [lift, bind_ok] at hsw
                obtain ⟨_, _, hsw⟩ := bind_ok_inv hsw
                obtain ⟨_, _, hsw⟩ := bind_ok_inv hsw
                have he' := (Prod.mk.inj (ok_inj hsw)).1
                rw [hdone] at he'
                cases he'
              · have he' := (Prod.mk.inj (ok_inj hsw)).1
                rw [hdone] at he'
                cases he'
          | some e0 =>
            have he' := (Prod.mk.inj (ok_inj hsw)).1
            rw [hdone] at he'
            injection he' with he''
            subst he''
            exact hcalls.1 e0 hopt
      · intro hans hsac
        cases hdone : done2 with
        | Err _ =>
          rw [hdone] at hcall
          exact absurd ((Prod.mk.inj (ok_inj hcall)).1.trans hans) (by simp)
        | Ok _ =>
          cases opt with
          | none => exact TcpLayerUser.send_after_close_rfc r tr t data hsac closeR hopt
          | some e0 =>
            have he' := (Prod.mk.inj (ok_inj hsw)).1
            rw [hdone] at he'
            cases he'
    | Close =>
      obtain ⟨⟨done2, row2⟩, hcl, hstep⟩ := bind_ok_inv hstep
      obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj hstep)
      subst e1 e2
      intro e hans
      cases hdone : done2 with
      | Ok _ =>
        rw [hdone] at hcall
        exact absurd ((Prod.mk.inj (ok_inj hcall)).1.trans hans) (by simp)
      | Err e' =>
        rw [hdone] at hcall
        have ee : e' = e := by
          have := (Prod.mk.inj (ok_inj hcall)).1.trans hans
          injection this
        subst ee
        unfold user.Conn.close at hcl
        have hcr_eq : user.Conn.close_refusal { r with now := i } = user.Conn.close_refusal r := by
          unfold user.Conn.close_refusal; rfl
        rw [hcr_eq] at hcl
        obtain ⟨opt, hopt, hcl⟩ := bind_ok_inv hcl
        cases opt with
        | none =>
          simp only [TcpLayerTopCloseSpec.close_finish_spec] at hcl
          cases hs : r.state <;> simp [hs] at hcl
          all_goals
            first
            | (have he' := hcl.1; rw [hdone] at he'; cases he')
            | (obtain ⟨_, _, hcl⟩ := bind_ok_inv hcl
               have he' := (Prod.mk.inj (ok_inj hcl)).1; rw [hdone] at he'; cases he')
            | (obtain ⟨_, _, hcl⟩ := bind_ok_inv hcl
               obtain ⟨_, _, hcl⟩ := bind_ok_inv hcl
               have he' := (Prod.mk.inj (ok_inj hcl)).1; rw [hdone] at he'; cases he')
            | (obtain ⟨_, _, hcl⟩ := bind_ok_inv hcl
               obtain ⟨_, _, hcl⟩ := bind_ok_inv hcl
               obtain ⟨_, _, hcl⟩ := bind_ok_inv hcl
               have he' := (Prod.mk.inj (ok_inj hcl)).1; rw [hdone] at he'; cases he')
        | some e0 =>
          have he' := (Prod.mk.inj (ok_inj hcl)).1
          rw [hdone] at he'
          injection he' with he''
          subst he''
          exact hcalls.2.1 e0 hopt
    | Abort =>
      obtain ⟨⟨done2, row2⟩, hab, hstep⟩ := bind_ok_inv hstep
      obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj hstep)
      subst e1 e2
      intro e hans
      cases hdone : done2 with
      | Ok _ =>
        rw [hdone] at hcall
        exact absurd ((Prod.mk.inj (ok_inj hcall)).1.trans hans) (by simp)
      | Err e' =>
        rw [hdone] at hcall
        have ee : e' = e := by
          have := (Prod.mk.inj (ok_inj hcall)).1.trans hans
          injection this
        subst ee
        unfold user.Conn.abort at hab
        have har_eq : user.Conn.abort_refusal { r with now := i } = user.Conn.abort_refusal r := by
          unfold user.Conn.abort_refusal; rfl
        rw [har_eq] at hab
        obtain ⟨opt, hopt, hab⟩ := bind_ok_inv hab
        cases opt with
        | none =>
          obtain ⟨_, _, hab⟩ := bind_ok_inv hab
          obtain ⟨_, _, hab⟩ := bind_ok_inv hab
          obtain ⟨_, _, hab⟩ := bind_ok_inv hab
          obtain ⟨_, _, hab⟩ := bind_ok_inv hab
          obtain ⟨_, _, hab⟩ := bind_ok_inv hab
          obtain ⟨_, _, hab⟩ := bind_ok_inv hab
          have he' := (Prod.mk.inj (ok_inj hab)).1
          rw [hdone] at he'
          cases he'
        | some e0 =>
          have he' := (Prod.mk.inj (ok_inj hab)).1
          rw [hdone] at he'
          injection he' with he''
          subst he''
          exact hcalls.2.2.1 e0 hopt
    | Receive _ => trivial

/-- Host-level `Tcp.connect` against `rfc/tcp` (`RefusedOk` and MUST-46
`Network.remoteGroup`). -/
theorem connect_rfc {M Bf Rn Rw Ow Msg : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    (s s' : Tcp M Bf Rn Rw Ow) (at' : Usize) (ends : conn.Ends) (now : U64)
    (res : core.result.Result Name user.CallError)
    (net : TcpProtoSpec.Network) (a : TcpProtoSpec.Agreed)
    (tr : List (TcpProtoSpec.Entry Msg)) (t : Nat)
    (localAddress : Option AddressesRoutes.Address)
    (o : Option (conn.Conn Bf Rn)) (back : Option (conn.Conn Bf Rn) → Rw)
    (hrow : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows at' = ok o)
    (hmut : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows at' = ok (o, back))
    (hconn : Tcp.connect mem s at' ends now = ok (res, s'))
    (prior : TcpProtoSpec.RefusedOk net a tr) :
    (o = none →
      res = .Err .InsufficientResources ∧
      (¬ (LIVE a tr) →
        TcpProtoSpec.RefusedOk net a
          (tr ++ [TcpProtoSpec.Entry.refused t (TcpProtoSpec.UserCall.openActive localAddress false none)
            .insufficientResources]))) ∧
    (∀ r, o = some r →
      (r.incarnation.state ≠ .Closed → r.incarnation.state ≠ .Listen → LIVE a tr ∧ TcpProtoSpec.listening tr = false) →
      ends.remote_port ≠ 0#u16 →
      (match ends.network with | .V4 _ d => d ≠ 0#u32 | .V6 _ d => d ≠ 0#u128) →
      net = net⟦ends.network⟧ →
      (Tcp.connect_conflicts mem s at' ends = ok true →
        res = .Err .ConnectionAlreadyExists) ∧
      (Tcp.connect_conflicts mem s at' ends = ok false →
        (∀ e, res = .Err e →
          TcpProtoSpec.RefusedOk net a
            (tr ++ [TcpProtoSpec.Entry.refused t (TcpProtoSpec.UserCall.openActive localAddress false none)
              (RFCERR e)])) ∧
        ((r.incarnation.state = .Closed ∨ r.incarnation.state = .Listen) → net.remoteGroup = true →
          res = .Err .InvalidRemote))) := by
  unfold Tcp.connect at hconn
  rw [hrow, bind_ok] at hconn
  refine ⟨?_, ?_⟩
  · intro ho
    rw [ho] at hconn
    simp only [core.option.Option.is_none, ↓reduceIte] at hconn
    refine ⟨(Prod.mk.inj (ok_inj hconn)).1.symm, fun hnl => ?_⟩
    unfold TcpProtoSpec.RefusedOk
    rw [TcpLayerUser.forall_snoc]
    exact ⟨prior, Or.inl hnl⟩
  · intro r ho heldR hport hrem haddr
    rw [ho] at hconn
    simp only [core.option.Option.is_none, Bool.false_eq_true, ↓reduceIte] at hconn
    obtain ⟨b1, hb1, hconn⟩ := bind_ok_inv hconn
    constructor
    · intro hconf
      rw [hconf] at hb1
      obtain rfl := ok_inj hb1
      simp only [↓reduceIte] at hconn
      exact (Prod.mk.inj (ok_inj hconn)).1.symm
    · intro hnoconf
      rw [hnoconf] at hb1
      obtain rfl := ok_inj hb1
      simp only [Bool.false_eq_true, ↓reduceIte] at hconn
      obtain ⟨⟨now1, s1⟩, hsc, hconn⟩ := bind_ok_inv hconn
      have hs1_rows : s1.rows = s.rows := by
        unfold Tcp.step_clock at hsc
        split at hsc <;> (have := (Prod.mk.inj (ok_inj hsc)).2; subst this; rfl)
      simp only [uncurry_apply_pair] at hconn
      obtain ⟨_, _, hconn⟩ := bind_ok_inv hconn
      rw [hs1_rows, hmut, bind_ok, ho] at hconn
      obtain ⟨⟨r1, row1⟩, hoa, hconn⟩ := bind_ok_inv hconn
      have hoa_rfc := TcpLayerUser.open_active_rfc r net a tr t localAddress ends prior heldR hport hrem haddr
      unfold user.Conn.open_active at hoa
      obtain ⟨opt, hopt, hoa⟩ := bind_ok_inv hoa
      constructor
      · intro e hres
        cases hr1 : r1 with
        | Ok _ =>
          rw [hr1] at hconn
          exact absurd ((Prod.mk.inj (ok_inj hconn)).1.trans hres) (by simp)
        | Err e' =>
          rw [hr1] at hconn
          have ee : e' = e := by
            have := (Prod.mk.inj (ok_inj hconn)).1.trans hres
            injection this
          subst ee
          cases opt with
          | none =>
            iterate 12 (obtain ⟨_, _, hoa⟩ := bind_ok_inv hoa)
            have he' := (Prod.mk.inj (ok_inj hoa)).1
            rw [hr1] at he'
            cases he'
          | some e0 =>
            have he' := (Prod.mk.inj (ok_inj hoa)).1
            rw [hr1] at he'
            injection he' with he''
            subst he''
            exact hoa_rfc.1 e0 hopt
      · intro hs hgrp
        have hinv := hoa_rfc.2 hs hgrp
        rw [hinv] at hopt
        have eopt := ok_inj hopt
        subst eopt
        have he' := (Prod.mk.inj (ok_inj hoa)).1
        rw [← he'] at hconn
        exact (Prod.mk.inj (ok_inj hconn)).1.symm

/-- Host-level `Tcp.listen` against `rfc/tcp` (`RefusedOk`). -/
theorem listen_call_rfc {M Bf Rn Rw Ow Msg : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    (s s' : Tcp M Bf Rn Rw Ow) (at' : Usize) (port : U16) (bound : conn.Bound)
    (res : core.result.Result Name user.CallError)
    (net : TcpProtoSpec.Network) (a : TcpProtoSpec.Agreed)
    (tr : List (TcpProtoSpec.Entry Msg)) (t : Nat)
    (localAddress : Option AddressesRoutes.Address)
    (o : Option (conn.Conn Bf Rn)) (back : Option (conn.Conn Bf Rn) → Rw)
    (hrow : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows at' = ok o)
    (hmut : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows at' = ok (o, back))
    (hlis : Tcp.listen mem s at' port bound = ok (res, s'))
    (prior : TcpProtoSpec.RefusedOk net a tr) :
    (o = none →
      res = .Err .InsufficientResources ∧
      (¬ (LIVE a tr) →
        TcpProtoSpec.RefusedOk net a
          (tr ++ [TcpProtoSpec.Entry.refused t (TcpProtoSpec.UserCall.openPassive localAddress)
            .insufficientResources]))) ∧
    (∀ r, o = some r →
      (r.incarnation.state = .Closed → ¬ (LIVE a tr)) →
      (r.incarnation.state = .Listen → TcpProtoSpec.listening tr = true) →
      (r.incarnation.state ≠ .Closed → r.incarnation.state ≠ .Listen → LIVE a tr ∧ TcpProtoSpec.listening tr = false) →
      (r.incarnation.send.fin ≠ .None → List.any tr TcpProtoSpec.Entry.closeCall = true) →
      (r.incarnation.send.fin ≠ .None → r.incarnation.state ≠ .Closed ∧ r.incarnation.state ≠ .Listen) →
      (r.incarnation.state = .FinWait1 ∨ r.incarnation.state = .FinWait2 ∨ r.incarnation.state = .Closing ∨
        r.incarnation.state = .LastAck ∨ r.incarnation.state = .TimeWait → r.incarnation.send.fin ≠ .None) →
      (Tcp.listen_conflicts mem s at' port bound = ok true →
        res = .Err .PortInUse) ∧
      (Tcp.listen_conflicts mem s at' port bound = ok false →
        ∀ e, res = .Err e →
          TcpProtoSpec.RefusedOk net a
            (tr ++ [TcpProtoSpec.Entry.refused t (TcpProtoSpec.UserCall.openPassive localAddress)
              (RFCERR e)]))) := by
  unfold Tcp.listen at hlis
  rw [hrow, bind_ok] at hlis
  refine ⟨?_, ?_⟩
  · intro ho
    rw [ho] at hlis
    simp only [core.option.Option.is_none, ↓reduceIte] at hlis
    refine ⟨(Prod.mk.inj (ok_inj hlis)).1.symm, fun hnl => ?_⟩
    unfold TcpProtoSpec.RefusedOk
    rw [TcpLayerUser.forall_snoc]
    exact ⟨prior, hnl⟩
  · intro r ho closedR listenR heldR finR finHeld afterFin
    rw [ho] at hlis
    simp only [core.option.Option.is_none, Bool.false_eq_true, ↓reduceIte] at hlis
    obtain ⟨b1, hb1, hlis⟩ := bind_ok_inv hlis
    constructor
    · intro hconf
      rw [hconf] at hb1
      obtain rfl := ok_inj hb1
      simp only [↓reduceIte] at hlis
      exact (Prod.mk.inj (ok_inj hlis)).1.symm
    · intro hnoconf e hres
      rw [hnoconf] at hb1
      obtain rfl := ok_inj hb1
      simp only [Bool.false_eq_true, ↓reduceIte] at hlis
      rw [hmut, bind_ok, ho] at hlis
      obtain ⟨⟨r1, row1⟩, hop, hlis⟩ := bind_ok_inv hlis
      have hcalls := TcpLayerUser.calls_rfc r net a tr t prior closedR listenR heldR finR finHeld afterFin [] localAddress
      unfold user.Conn.open_passive at hop
      obtain ⟨opt, hopt, hop⟩ := bind_ok_inv hop
      cases hr1 : r1 with
      | Ok _ =>
        rw [hr1] at hlis
        exact absurd ((Prod.mk.inj (ok_inj hlis)).1.trans hres) (by simp)
      | Err e' =>
        rw [hr1] at hlis
        have ee : e' = e := by
          have := (Prod.mk.inj (ok_inj hlis)).1.trans hres
          injection this
        subst ee
        cases opt with
        | none =>
          iterate 3 (obtain ⟨_, _, hop⟩ := bind_ok_inv hop)
          have he' := (Prod.mk.inj (ok_inj hop)).1
          rw [hr1] at he'
          cases he'
        | some e0 =>
          have he' := (Prod.mk.inj (ok_inj hop)).1
          rw [hr1] at he'
          injection he' with he''
          subst he''
          exact hcalls.2.2.2 e0 hopt

/-! ## Whole-host ingress (`Tcp.take`) -/

private theorem parseOptions_err : ∀ (n : Nat) (bs : TcpProtoSpec.Bytes) (e : TcpProtoSpec.DecodeError),
    bs.length ≤ n → TcpProtoSpec.parseOptions bs = .error e →
    (∃ k, e = .illegalOptionLength k) ∨ e = .nonZeroPadding
  | 0, [], _, _, h => by simp [TcpProtoSpec.parseOptions] at h
  | 0, _ :: _, _, hn, _ => by simp at hn
  | n + 1, [], _, _, h => by simp [TcpProtoSpec.parseOptions] at h
  | n + 1, [k], e, _, h => by
    unfold TcpProtoSpec.parseOptions at h
    split at h
    · cases h
    · split at h
      · cases h
      · cases h; exact Or.inl ⟨k, rfl⟩
  | n + 1, k :: l :: body, e, hn, h => by
    unfold TcpProtoSpec.parseOptions at h
    by_cases h1 : k = TcpProtoSpec.kindEol
    · simp only [h1, ↓reduceIte] at h
      split at h
      · cases h
      · cases h; exact Or.inr rfl
    · simp only [h1, ↓reduceIte] at h
      by_cases h2 : k = TcpProtoSpec.kindNop
      · simp only [h2, ↓reduceIte] at h
        exact parseOptions_err n (l :: body) e (by simp only [List.length_cons] at hn ⊢; omega) h
      · simp only [h2, ↓reduceIte] at h
        by_cases h3 : l.toNat < 2 ∨ body.length < l.toNat - 2
        · simp only [h3, ↓reduceIte] at h; cases h; exact Or.inl ⟨k, rfl⟩
        · simp only [h3, ↓reduceIte] at h
          by_cases h4 : TcpProtoSpec.wrongLength k l.toNat = true
          · simp only [h4, ↓reduceIte] at h; cases h; exact Or.inl ⟨k, rfl⟩
          · simp only [h4, Bool.false_eq_true, ↓reduceIte] at h
            cases hr : TcpProtoSpec.parseOptions (body.drop (l.toNat - 2)) with
            | ok _ => rw [hr] at h; cases h
            | error e' =>
              rw [hr] at h
              have heq : e' = e := Except.error.inj h
              subst heq
              exact parseOptions_err n (body.drop (l.toNat - 2)) e'
                (by simp only [List.length_cons] at hn; have := List.length_drop (l := body) (i := l.toNat - 2); omega) hr

private theorem decode_err_received (net : TcpProtoSpec.Network) (bs : TcpProtoSpec.Bytes)
    (e : TcpProtoSpec.DecodeError) (h : TcpProtoSpec.decode net bs = .error e) :
    TcpProtoSpec.Received net bs (.drop e) := by
  unfold TcpProtoSpec.Received
  unfold TcpProtoSpec.decode at h
  by_cases h1 : bs.length < TcpProtoSpec.fixedHeaderLen
  · simp only [h1, ↓reduceIte, Except.error.injEq] at h; subst h; exact h1
  · simp only [h1, ↓reduceIte] at h
    by_cases h2 : TcpProtoSpec.maxSegmentLen net < bs.length
    · simp only [h2, ↓reduceIte, Except.error.injEq] at h; subst h; exact h2
    · simp only [h2, ↓reduceIte] at h
      by_cases h3 : (TcpProtoSpec.parseHeader bs).dataOffset < 5
      · simp only [h3, ↓reduceIte, Except.error.injEq] at h; subst h; exact ⟨by omega, h3⟩
      · simp only [h3, ↓reduceIte] at h
        by_cases h4 : bs.length < 4 * (TcpProtoSpec.parseHeader bs).dataOffset
        · simp only [h4, ↓reduceIte, Except.error.injEq] at h; subst h; exact ⟨by omega, h4⟩
        · simp only [h4, ↓reduceIte] at h
          cases h5 : TcpProtoSpec.checksumOk net bs with
          | false =>
            simp only [h5, Bool.not_false, ↓reduceIte, Except.error.injEq] at h
            subst h; exact ⟨by omega, h5⟩
          | true =>
            simp only [h5, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
            cases hp : TcpProtoSpec.parseOptions (TcpProtoSpec.optionArea bs) with
            | ok _ => rw [hp] at h; cases h
            | error e' =>
              rw [hp] at h
              have heq : e' = e := Except.error.inj h
              subst heq
              rcases parseOptions_err _ _ e' (Nat.le_refl _) hp with ⟨k, rfl⟩ | rfl
              · exact ⟨by omega, by omega, by omega, by omega, h5, hp⟩
              · exact ⟨by omega, by omega, by omega, by omega, h5, hp⟩

private theorem decode_rfc_clean (network : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) :
    ∃ r, fictionet_proto_tcp.segment.decode network bytes = ok r ∧
      (∀ e, TcpProtoSpec.decode net⟦network⟧ ⟪bytes.val⟫ = .error e →
        ∃ err, r = .Err err) ∧
      (∀ seg, TcpProtoSpec.decode net⟦network⟧ ⟪bytes.val⟫ = .ok seg →
        ∃ d, r = .Ok d ∧ seg.header = {
          srcPort := UInt16.ofNat d.fields.source_port.val,
          dstPort := UInt16.ofNat d.fields.destination_port.val,
          seq := UInt32.ofNat d.fields.sequence.val,
          ack := UInt32.ofNat d.fields.acknowledgment.val,
          dataOffset := d.fields.data_offset.val,
          reserved := d.fields.reserved.val,
          flags := TcpProtoSpec.Flags.ofNat d.fields.flags.val,
          window := UInt16.ofNat d.fields.window.val,
          checksum := UInt16.ofNat d.fields.checksum.val,
          urgent := UInt16.ofNat d.fields.urgent.val }) := by
  cases network with
  | V4 ns nd =>
    obtain ⟨r, hr, hm⟩ := TcpSegmentRfc.decode_rfc (.V4 ns nd) bytes
    refine ⟨r, hr, ?_, ?_⟩
    · intro e h
      rw [h] at hm
      cases r with
      | Ok _ => exact hm.elim
      | Err err => exact ⟨err, rfl⟩
    · intro seg h
      rw [h] at hm
      cases r with
      | Err _ => exact hm.elim
      | Ok d => exact ⟨d, rfl, hm.1⟩
  | V6 ns nd =>
    obtain ⟨r, hr, hm⟩ := TcpSegmentRfc.decode_rfc (.V6 ns nd) bytes
    refine ⟨r, hr, ?_, ?_⟩
    · intro e h
      rw [h] at hm
      cases r with
      | Ok _ => exact hm.elim
      | Err err => exact ⟨err, rfl⟩
    · intro seg h
      rw [h] at hm
      cases r with
      | Err _ => exact hm.elim
      | Ok d => exact ⟨d, rfl, hm.1⟩

private theorem optionsTolerated_exists : ∀ bs : TcpProtoSpec.Bytes,
    ∃ os, TcpProtoSpec.OptionsTolerated bs os := by
  intro bs
  induction h : bs.length using Nat.strong_induction_on generalizing bs with
  | h n ih =>
    cases bs with
    | nil => exact ⟨[], .nil⟩
    | cons k rest =>
      by_cases heol : k = TcpProtoSpec.kindEol
      · subst heol; exact ⟨[], .eol rest⟩
      · by_cases hnop : k = TcpProtoSpec.kindNop
        · subst hnop
          obtain ⟨os, hos⟩ := ih rest.length (by simp at h; omega) rest rfl
          exact ⟨os, .nop hos⟩
        · cases rest with
          | nil => exact ⟨[], .stopIllegal heol hnop trivial⟩
          | cons l body =>
            by_cases hill : l.toNat < 2 ∨ body.length < l.toNat - 2
            · exact ⟨[], .stopIllegal heol hnop hill⟩
            · push Not at hill
              have hlt : (body.drop (l.toNat - 2)).length < n := by
                simp at h; simp; omega
              obtain ⟨os, hos⟩ := ih _ hlt (body.drop (l.toNat - 2)) rfl
              cases hw : TcpProtoSpec.wrongLength k l.toNat with
              | true =>
                exact ⟨os, .skipWrongLength heol hnop hill.1 hill.2 hw hos⟩
              | false =>
                exact ⟨TcpProtoSpec.decodeOption k (body.take (l.toNat - 2)) :: os,
                  .option heol hnop hill.1 hill.2 hw hos⟩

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

theorem matches_peer_eq_matches_row {B E : Type} (row : conn.Conn B E)
    (network : fictionet_proto_tcp.segment.Network) (sp dp : U16) (ends : conn.Ends)
    (hends : ends_of network sp dp = ok ends) :
    matches_peer row network sp dp = matches_row row ends := by
  have hb_eq : bound_to_peer row.bound network = bound_to row.bound ends.network := by
    cases network <;> unfold ends_of at hends <;> obtain rfl := ok_inj hends <;>
      cases row.bound <;> rfl
  have hs_eq : (if (row.ends.local_port != dp) || (row.ends.remote_port != sp) then ok Match.No else
      match (generalizing := false) row.ends.network with
      | .V4 l r => match (generalizing := false) network with
        | .V4 p u => if (l = u) && (r = p) then ok Match.Connection else ok Match.No
        | .V6 _ _ => ok Match.No
      | .V6 l r => match (generalizing := false) network with
        | .V4 _ _ => ok Match.No
        | .V6 p u => if (l = u) && (r = p) then ok Match.Connection else ok Match.No) =
      (same_ends row.ends ends >>= fun b2 => if b2 then ok Match.Connection else ok Match.No) := by
    cases network <;> unfold ends_of at hends <;> obtain rfl := ok_inj hends <;>
      unfold same_ends <;> cases row.ends.network <;>
      simp only [bind_ok] <;>
      by_cases h1 : row.ends.local_port = dp <;> by_cases h2 : row.ends.remote_port = sp <;>
      simp [h1, h2]
  have hdp : ends.local_port = dp := by
    cases network <;> unfold ends_of at hends <;> obtain rfl := ok_inj hends <;> rfl
  unfold matches_peer matches_peer_early matches_row
  cases row.incarnation.state <;> simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, hb_eq, hdp]
  all_goals exact hs_eq

private theorem matches_row_ok {B E : Type} (row : conn.Conn B E) (ends : conn.Ends) :
    ∃ m, matches_row row ends = ok m := by
  obtain ⟨m, hm, -, -⟩ := TcpLayerDispatch.matches_row_spec row ends
  exact ⟨m, hm⟩

private theorem find_for_loop_eq {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    (t : Rw) (rs : List (Option (conn.Conn Bf Rn)))
    (network : fictionet_proto_tcp.segment.Network) (sp dp : U16) (ends : conn.Ends)
    (hends : ends_of network sp dp = ok ends) (count : Usize)
    (hlen : count.val = rs.length)
    (hrow : ∀ i : Usize, i.val < rs.length →
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row t i = ok (rs[i.val]?.join)) :
    ∀ (n : Nat) (listener at' : Usize), count.val - at'.val ≤ n →
      Tcp.find_for_loop mem t network sp dp count listener at' =
        Tcp.find_loop mem t ends count listener at'
  | 0, listener, at', hn => by
    have hge : ¬ at' < count := by
      intro hlt; have : at'.val < count.val := hlt; omega
    unfold Tcp.find_for_loop Tcp.find_loop
    simp only [hge, ↓reduceIte]
  | n + 1, listener, at', hn => by
    unfold Tcp.find_for_loop Tcp.find_loop
    by_cases hlt : at' < count
    · simp only [hlt, ↓reduceIte]
      have hltv : at'.val < count.val := hlt
      rw [hrow at' (by omega), bind_ok, bind_ok]
      cases hrs : rs[at'.val]?.join with
      | none =>
        dsimp only
        obtain ⟨at1, hat1, hat1v⟩ := ok_of_spec (UScalar.add_spec (x := at') (y := 1#usize) (by scalar_tac))
        rw [hat1, bind_ok, bind_ok]
        exact find_for_loop_eq t rs network sp dp ends hends count hlen hrow n listener at1 (by simp at hat1v; omega)
      | some row =>
        dsimp only
        rw [matches_peer_eq_matches_row row network sp dp ends hends]
        obtain ⟨m, hm⟩ := matches_row_ok row ends
        rw [hm, bind_ok, bind_ok]
        cases m with
        | Connection => rfl
        | Listener =>
          obtain ⟨at1, hat1, hat1v⟩ := ok_of_spec (UScalar.add_spec (x := at') (y := 1#usize) (by scalar_tac))
          by_cases hlc : listener = count
          · simp only [hlc, ↓reduceIte, bind_ok, hat1]
            exact find_for_loop_eq t rs network sp dp ends hends count hlen hrow n at' at1 (by simp at hat1v; omega)
          · simp only [hlc, ↓reduceIte, bind_ok, hat1]
            exact find_for_loop_eq t rs network sp dp ends hends count hlen hrow n listener at1 (by simp at hat1v; omega)
        | No =>
          obtain ⟨at1, hat1, hat1v⟩ := ok_of_spec (UScalar.add_spec (x := at') (y := 1#usize) (by scalar_tac))
          rw [hat1, bind_ok, bind_ok]
          exact find_for_loop_eq t rs network sp dp ends hends count hlen hrow n listener at1 (by simp at hat1v; omega)
    · simp only [hlt, ↓reduceIte]

private theorem find_for_eq_find {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    (s : Tcp M Bf Rn Rw Ow) (rs : List (Option (conn.Conn Bf Rn))) (count : Usize)
    (network : fictionet_proto_tcp.segment.Network) (sp dp : U16)
    (ends : conn.Ends) (hends : ends_of network sp dp = ok ends)
    (hcnt : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows = ok count)
    (hlen : count.val = rs.length)
    (hrow : ∀ i : Usize, i.val < rs.length →
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows i = ok (rs[i.val]?.join)) :
    Tcp.find_for mem s network sp dp = Tcp.find mem s ends := by
  unfold Tcp.find_for Tcp.find
  rw [hcnt, bind_ok, bind_ok]
  exact find_for_loop_eq s.rows rs network sp dp ends hends count hlen hrow count.val count 0#usize (by omega)

private theorem be32_facts (bytes : Slice U8) (at' : Usize) (k : Nat) (hk : at'.val = k) (w : U32)
    (h : be32 bytes at' = ok w) :
    k + 4 ≤ bytes.length ∧
    w.val = bytes.val[k]!.val * 16777216 + bytes.val[k + 1]!.val * 65536 +
      bytes.val[k + 2]!.val * 256 + bytes.val[k + 3]!.val ∧
    (Wire.words16 [bytes.val[k]!, bytes.val[k + 1]!,
      bytes.val[k + 2]!, bytes.val[k + 3]!]).sum % 65535 = w.val % 65535 := by
  subst hk
  have hb_eq : be32 bytes at' = fictionet_proto_tcp.segment.be32 bytes at' := by
    unfold be32 fictionet_proto_tcp.segment.be32; rfl
  rw [hb_eq] at h
  have hlt : at'.val + 4 ≤ bytes.length := by
    unfold fictionet_proto_tcp.segment.be32 at h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨i3, hi3, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨i5, hi5, h⟩ := bind_ok_inv h
    obtain ⟨_, hi6, _⟩ := bind_ok_inv h
    have h1 := TcpLayerArrive.add_ok _ _ _ hi1
    have h3 := TcpLayerArrive.add_ok _ _ _ hi3
    have h5 := TcpLayerArrive.add_ok _ _ _ hi5
    have hi6lt : i5.val < bytes.length := by
      unfold Slice.index_usize at hi6
      split at hi6
      · simp at hi6
      · rename_i x hget
        have hget' : bytes.val[i5.val]? = some x := hget
        exact (List.getElem?_eq_some_iff.mp hget').1
    simp at h5; omega
  obtain ⟨w', hw', hwv⟩ := ok_of_spec (TcpSegmentRfc.be32_spec bytes at' hlt)
  rw [h] at hw'
  obtain rfl := ok_inj hw'
  have h0 : bytes.val[at'.val]!.val < 256 := by have := bytes.val[at'.val]!.hBounds; simpa using this
  have h1 : bytes.val[at'.val + 1]!.val < 256 := by have := bytes.val[at'.val + 1]!.hBounds; simpa using this
  have h2 : bytes.val[at'.val + 2]!.val < 256 := by have := bytes.val[at'.val + 2]!.hBounds; simpa using this
  have h3 : bytes.val[at'.val + 3]!.val < 256 := by have := bytes.val[at'.val + 3]!.hBounds; simpa using this
  have hwv' : w.val = bytes.val[at'.val]!.val * 16777216 + bytes.val[at'.val + 1]!.val * 65536 +
      bytes.val[at'.val + 2]!.val * 256 + bytes.val[at'.val + 3]!.val := by
    rw [hwv]; omega
  refine ⟨hlt, hwv', ?_⟩
  simp only [Wire.words16, List.sum_cons, List.sum_nil, Nat.add_zero]
  rw [hwv']
  have : bytes.val[at'.val]!.val * 16777216 + bytes.val[at'.val + 1]!.val * 65536 +
      bytes.val[at'.val + 2]!.val * 256 + bytes.val[at'.val + 3]!.val =
      (bytes.val[at'.val]!.val * 256 + bytes.val[at'.val + 1]!.val) * 65535 +
      (bytes.val[at'.val]!.val * 256 + bytes.val[at'.val + 1]!.val +
        (bytes.val[at'.val + 2]!.val * 256 + bytes.val[at'.val + 3]!.val)) := by ring
  rw [this, Nat.mul_add_mod_self_right]

private theorem pseudo_const_flip (net : fictionet_proto_tcp.segment.Network) (sp dp : U16)
    (ends : conn.Ends) (hends : ends_of net sp dp = ok ends) :
    fictionet_proto_tcp.segment.pseudo_const ends.network =
      fictionet_proto_tcp.segment.pseudo_const net := by
  cases net with
  | V4 s d =>
    unfold ends_of at hends; obtain rfl := ok_inj hends
    unfold fictionet_proto_tcp.segment.pseudo_const
    simp only [lift, bind_ok]
    have hs : (UScalar.cast UScalarTy.U64 s).val < 4294967296 := by
      rw [UScalar.cast_val_eq]; have := s.hBounds; simp at this ⊢; omega
    have hd : (UScalar.cast UScalarTy.U64 d).val < 4294967296 := by
      rw [UScalar.cast_val_eq]; have := d.hBounds; simp at this ⊢; omega
    obtain ⟨a, ha, hav⟩ := ok_of_spec (UScalar.add_spec (x := UScalar.cast UScalarTy.U64 d)
      (y := UScalar.cast UScalarTy.U64 s) (by scalar_tac))
    obtain ⟨b, hb, hbv⟩ := ok_of_spec (UScalar.add_spec (x := UScalar.cast UScalarTy.U64 s)
      (y := UScalar.cast UScalarTy.U64 d) (by scalar_tac))
    have hab : a = b := UScalar.eq_of_val_eq (by omega)
    rw [ha, hb, hab]
  | V6 s d =>
    unfold ends_of at hends; obtain rfl := ok_inj hends
    unfold fictionet_proto_tcp.segment.pseudo_const
    dsimp only
    obtain ⟨qs, hqs, -, hqsl⟩ := ok_of_spec (TcpSegmentRfc.quads_spec s)
    obtain ⟨qd, hqd, -, hqdl⟩ := ok_of_spec (TcpSegmentRfc.quads_spec d)
    simp only [hqs, hqd, bind_ok]
    obtain ⟨a, ha, hav⟩ := ok_of_spec (UScalar.add_spec (x := qd) (y := qs) (by scalar_tac))
    obtain ⟨b, hb, hbv⟩ := ok_of_spec (UScalar.add_spec (x := qs) (y := qd) (by scalar_tac))
    have hab : a = b := UScalar.eq_of_val_eq (by omega)
    rw [ha, hb, hab]

private theorem max_segment_len_flip (net : fictionet_proto_tcp.segment.Network) (sp dp : U16)
    (ends : conn.Ends) (hends : ends_of net sp dp = ok ends) :
    fictionet_proto_tcp.segment.max_segment_len ends.network =
      fictionet_proto_tcp.segment.max_segment_len net := by
  cases net <;> unfold ends_of at hends <;> obtain rfl := ok_inj hends <;> rfl

private theorem holds_value_iff_checksumOk (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (h20 : 20 ≤ bytes.length)
    (hmax : bytes.length ≤ TcpProtoSpec.maxSegmentLen (TcpSegmentRfc.netOf net))
    (sum : fictionet_codec.checksum.Internet) (v : U16)
    (hh : CodecMeaning.Holds sum (TcpSegmentRfc.pseudoBytes net bytes.length ++ bytes.val))
    (hv : fictionet_codec.checksum.Internet.value sum = ok v) :
    (v = 0#u16) ↔ TcpProtoSpec.checksumOk (TcpSegmentRfc.netOf net) (TcpSegmentRfc.tb bytes.val) = true := by
  obtain ⟨b, hb, hbeq⟩ := ok_of_spec (TcpSegmentRfc.checksum_ok_spec net bytes h20 hmax)
  have hmx : TcpProtoSpec.maxSegmentLen (TcpSegmentRfc.netOf net) ≤ 65535 := by
    cases net <;> simp [TcpSegmentRfc.netOf, TcpProtoSpec.maxSegmentLen]
  unfold fictionet_proto_tcp.segment.checksum_ok at hb
  dsimp only at hb
  obtain ⟨p, hp, hp_mod, hp_ge, hp_wge, -⟩ := ok_of_spec
    (TcpSegmentRfc.pseudo_sum_spec net (Slice.len bytes) (by simp only [Slice.len_val]; omega))
  rw [hp, bind_ok] at hb
  simp only [Slice.len_val] at hp_mod hp_wge
  obtain ⟨c, hc, hcv⟩ := ok_of_spec (CodecMeaning.internet_spec bytes)
  rw [hc, bind_ok] at hb
  simp only [lift, bind_ok] at hb
  obtain ⟨tot, htot, hb⟩ := bind_ok_inv hb
  obtain ⟨st, hst, hb⟩ := bind_ok_inv hb
  obtain ⟨v', hv', hb⟩ := bind_ok_inv hb
  have hbe : b = decide (v' = 0#u16) := (ok_inj hb).symm
  have hnot : (~~~c).val = 65535 - c.val := by
    show (~~~c.bv).toNat = _; rw [BitVec.toNat_not]; rfl
  have hfrom := core.convert.num.FromU64U16.from_val_eq (~~~c)
  have hos : Wire.onesSum bytes.val = Wire.foldCarries (Wire.words16 bytes.val).sum := rfl
  have hos1 := Wire.foldCarries_lt (Wire.words16 bytes.val).sum
  have hic : Wire.internetChecksum bytes.val = 65535 - Wire.onesSum bytes.val := rfl
  have htotv : tot.val = p.val + Wire.foldCarries (Wire.words16 bytes.val).sum := by
    rw [TcpLayerArrive.add_ok _ _ _ htot, hfrom, hnot, hcv, hic, hos]; omega
  have hfc_mod := TcpSegmentRfc.foldCarries_mod65535 (Wire.words16 bytes.val).sum
  have hmod : tot.val % 65535 =
      (Wire.words16 (TcpSegmentRfc.pseudoBytes net bytes.length ++ bytes.val)).sum % 65535 := by
    rw [Wire.words16_sum_append _ _ (TcpSegmentRfc.pseudoBytes_even _ _), htotv,
      Nat.add_mod, hp_mod, hfc_mod, ← Nat.add_mod]
  have hsum_pos : 0 < (Wire.words16 (TcpSegmentRfc.pseudoBytes net bytes.length ++ bytes.val)).sum := by
    rw [Wire.words16_sum_append _ _ (TcpSegmentRfc.pseudoBytes_even _ _)]; omega
  have htot_ge : 6 ≤ tot.val := by omega
  obtain ⟨st', hst', hodd', hstv'⟩ := ok_of_spec (CodecMeaning.of_total_spec tot)
  rw [hst] at hst'; obtain rfl := ok_inj hst'
  obtain ⟨v1, hv1, hv1v⟩ := ok_of_spec (CodecMeaning.value_spec st)
  rw [hv'] at hv1; obtain rfl := ok_inj hv1
  obtain ⟨v2, hv2, hv2v⟩ := ok_of_spec (CodecMeaning.value_holds sum _ hh)
  rw [hv] at hv2; obtain rfl := ok_inj hv2
  have hfc_eq : Wire.foldCarries tot.val =
      Wire.foldCarries (Wire.words16 (TcpSegmentRfc.pseudoBytes net bytes.length ++ bytes.val)).sum :=
    CodecMeaning.foldCarries_congr hmod (by omega)
  have hvv' : v = v' := by
    apply UScalar.eq_of_val_eq
    rw [hv1v, CodecMeaning.pendingSum, hodd', hstv', hfc_eq, hv2v, Wire.internetChecksum, Wire.onesSum]
  rw [hvv', ← hbeq, hbe]
  simp

private theorem copy_into_free_facts {B : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (r r' : ring.Ring B)
    (sum sum' : fictionet_codec.checksum.Internet) (data st : Slice U8)
    (hst : iR.as_ref r.storage = ok st) (hcap : 0 < st.length) (hcnt : 0 < data.length)
    (hsz : data.length + 8 ≤ Usize.max)
    (h : ring.Ring.copy_into_free iR iM r sum data = ok (r', sum')) :
    (∃ st', r' = { r with storage := st' }) ∧ sum' = data.val.foldl CodecMeaning.ibyte sum := by
  unfold ring.Ring.copy_into_free at h
  rw [hst, bind_ok] at h
  have hne0 : ((Slice.len st = 0#usize) || (Slice.len data = 0#usize)) = false := by
    have h1 : Slice.len st ≠ 0#usize := fun e => by
      have := congrArg UScalar.val e; simp only [Slice.len_val] at this; change st.length = 0 at this; omega
    have h2 : Slice.len data ≠ 0#usize := fun e => by
      have := congrArg UScalar.val e; simp only [Slice.len_val] at this; change data.length = 0 at this; omega
    simp [h1, h2]
  simp only [hne0, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨at', _, h⟩ := bind_ok_inv h
  obtain ⟨i1, _, h⟩ := bind_ok_inv h
  obtain ⟨first, hfirst, h⟩ := bind_ok_inv h
  have hfle : first.val ≤ data.length := by
    split at hfirst
    · rw [← ok_inj hfirst]; simp
    · rename_i hlt
      have : ¬ data.length < i1.val := by
        intro h'; apply hlt; simpa [TcpLayerArrive.uscalar_lt_iff] using h'
      rw [← ok_inj hfirst]; omega
  obtain ⟨s1, hs1, h⟩ := bind_ok_inv h
  obtain ⟨s1', hs1', hs1v, hs1l⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := first } data hfle)
  rw [Slice.index_SliceIndexRangeToUsizeSliceInst, hs1'] at hs1
  obtain rfl := ok_inj hs1
  obtain ⟨⟨s2, back0⟩, _, h⟩ := bind_ok_inv h
  obtain ⟨i2, hi2, h⟩ := bind_ok_inv h
  have hi2v := TcpLayerArrive.add_ok _ _ _ hi2
  obtain ⟨⟨s3, back1⟩, hs3, h⟩ := bind_ok_inv h
  have hs3l : s3.val.length = first.val := by
    have h' := hs3
    simp only [Slice.index_mut_SliceIndexRangeUsizeSliceInst,
      core.slice.index.SliceIndexRangeUsizeSlice.index_mut] at h'
    split at h'
    · rename_i hc
      obtain ⟨rfl, -⟩ := Prod.mk.inj (ok_inj h')
      have hc2 : i2.val ≤ s2.val.length := by
        have := (TcpLayerArrive.uscalar_le_iff i2 (Slice.len s2)).mp hc.2
        simpa [Slice.len_val, Slice.length] using this
      simp only [Slice.slice, Slice.from_val, List.slice, List.length_take, List.length_drop, hi2v]; omega
    · simp at h'
  obtain ⟨⟨_, sum1, s4⟩, hc1, h⟩ := bind_ok_inv h
  have hs1l' : s1'.val.length = first.val := hs1l
  obtain ⟨p1, hp1, -, hsum1, -⟩ := ok_of_spec (CodecMeaning.copy_spec sum s1' s3
    (by rw [hs1l', hs3l])
    (by rw [hs1l']; omega))
  rw [hc1] at hp1
  obtain rfl := ok_inj hp1
  simp only at hsum1
  split at h
  · rename_i hlt
    have hltv : first.val < data.length := by simpa [TcpLayerArrive.uscalar_lt_iff] using hlt
    obtain ⟨s5, hs5, h⟩ := bind_ok_inv h
    have hs5v : s5.val = data.val.slice first.val data.length := by
      have h' := hs5
      simp only [Slice.index_SliceIndexRangeUsizeSliceInst,
        core.slice.index.SliceIndexRangeUsizeSlice.index] at h'
      split at h'
      · rw [← ok_inj h']; simp [Slice.slice, Slice.len_val]
      · simp at h'
    have hs5l' : s5.val.length = data.length - first.val := by
      rw [hs5v]; simp only [List.slice, List.length_take, List.length_drop, Slice.length]; omega
    obtain ⟨⟨s7, back2⟩, _, h⟩ := bind_ok_inv h
    obtain ⟨i3, hi3, h⟩ := bind_ok_inv h
    have hi3v := (TcpLayerArrive.sub_ok _ _ _ hi3).2
    simp only [Slice.len_val] at hi3v
    obtain ⟨⟨s8, back3⟩, hs8, h⟩ := bind_ok_inv h
    have hs8l : s8.val.length = data.length - first.val := by
      have h' := hs8
      simp only [Slice.index_mut_SliceIndexRangeToUsizeSliceInst,
        core.slice.index.SliceIndexRangeToUsizeSlice.index_mut] at h'
      split at h'
      · rename_i hc
        obtain ⟨rfl, -⟩ := Prod.mk.inj (ok_inj h')
        have hc' : i3.val ≤ s7.val.length := by
          have := (TcpLayerArrive.uscalar_le_iff i3 (Slice.len s7)).mp hc
          simpa [Slice.len_val, Slice.length] using this
        simp only [Slice.slice, Slice.from_val, List.slice, List.length_take, List.length_drop, Nat.sub_zero, hi3v]; omega
      · simp at h'
    obtain ⟨⟨_, sum2, s9⟩, hc2, h⟩ := bind_ok_inv h
    obtain ⟨p2, hp2, -, hsum2, -⟩ := ok_of_spec (CodecMeaning.copy_spec sum1 s5 s8
      (by rw [hs5l', hs8l])
      (by rw [hs5l']; omega))
    rw [hc2] at hp2
    obtain rfl := ok_inj hp2
    simp only at hsum2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
    refine ⟨⟨_, rfl⟩, ?_⟩
    rw [hsum2, hsum1, ← List.foldl_append]
    have hs15 : s1'.val ++ s5.val = data.val := by
      have h1 : s1'.val = data.val.take first.val := by
        simpa [List.slice] using hs1v
      have h5 : s5.val = data.val.drop first.val := by
        rw [hs5v]; simp only [List.slice, Slice.length]
        exact List.take_of_length_le (by simp)
      rw [h1, h5, List.take_append_drop]
    rw [hs15]
  · rename_i hge
    have hfeq : first.val = data.length := by
      have : ¬ first.val < data.length := fun h' => hge (by simpa [TcpLayerArrive.uscalar_lt_iff] using h')
      omega
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
    refine ⟨⟨_, rfl⟩, ?_⟩
    have hs1d : s1'.val = data.val := by
      have : s1'.val = data.val.take first.val := by simpa [List.slice] using hs1v
      rw [this, hfeq, List.take_of_length_le (by simp [Slice.length])]
    rw [hsum1, hs1d]

private theorem parseOptions_nop_nop_ts (a b c d e f g h : UInt8) :
    ∃ os, TcpProtoSpec.parseOptions [1, 1, 8, 10, a, b, c, d, e, f, g, h] = .ok os := by
  simp [TcpProtoSpec.parseOptions, TcpProtoSpec.kindEol, TcpProtoSpec.kindNop,
    TcpProtoSpec.wrongLength, TcpProtoSpec.lengthRule, TcpProtoSpec.kindMss,
    TcpProtoSpec.kindWindowScale, TcpProtoSpec.kindSackPermitted,
    TcpProtoSpec.kindTimestamps, TcpProtoSpec.kindSack]

private theorem parseOptions_ts_eol_eol (a b c d e f g h : UInt8) :
    ∃ os, TcpProtoSpec.parseOptions [8, 10, a, b, c, d, e, f, g, h, 0, 0] = .ok os := by
  simp [TcpProtoSpec.parseOptions, TcpProtoSpec.kindEol, TcpProtoSpec.kindNop,
    TcpProtoSpec.wrongLength, TcpProtoSpec.lengthRule, TcpProtoSpec.kindMss,
    TcpProtoSpec.kindWindowScale, TcpProtoSpec.kindSackPermitted,
    TcpProtoSpec.kindTimestamps, TcpProtoSpec.kindSack]

private theorem drop_take_step (l : List U8) (k n : Nat) (h : k < l.length) :
    (l.drop k).take (n + 1) = l[k]! :: (l.drop (k + 1)).take n := by
  rw [TcpSegmentRfc.drop_cons_bang l k h, List.take_succ_cons]

private theorem list_take_20 (l : List U8) (h : 20 ≤ l.length) :
    l.take 20 =
      [l[0]!, l[1]!, l[2]!, l[3]!, l[4]!, l[5]!, l[6]!, l[7]!, l[8]!, l[9]!,
       l[10]!, l[11]!, l[12]!, l[13]!, l[14]!, l[15]!, l[16]!, l[17]!, l[18]!, l[19]!] := by
  rw [← List.drop_zero (l := l)]
  repeat (rw [drop_take_step l _ _ (by omega)])
  simp

private theorem list_drop20_take12 (l : List U8) (h : 32 ≤ l.length) :
    (l.drop 20).take 12 =
      [l[20]!, l[21]!, l[22]!, l[23]!, l[24]!, l[25]!, l[26]!, l[27]!, l[28]!, l[29]!, l[30]!, l[31]!] := by
  repeat (rw [drop_take_step l _ _ (by omega)])
  simp

private theorem words16_take20_mod (l : List U8) (h : 20 ≤ l.length) :
    (Wire.words16 (l.take 20)).sum % 65535 =
      ((Wire.words16 [l[0]!, l[1]!, l[2]!, l[3]!]).sum +
       (Wire.words16 [l[4]!, l[5]!, l[6]!, l[7]!]).sum +
       (Wire.words16 [l[8]!, l[9]!, l[10]!, l[11]!]).sum +
       (Wire.words16 [l[12]!, l[13]!, l[14]!, l[15]!]).sum +
       (Wire.words16 [l[16]!, l[17]!, l[18]!, l[19]!]).sum) % 65535 := by
  rw [list_take_20 l h]
  simp only [Wire.words16, List.sum_cons, List.sum_nil, Nat.add_zero, Nat.add_assoc]

private theorem words16_take12_mod (l : List U8) (h : 32 ≤ l.length) :
    (Wire.words16 ((l.drop 20).take 12)).sum % 65535 =
      ((Wire.words16 [l[20]!, l[21]!, l[22]!, l[23]!]).sum +
       (Wire.words16 [l[24]!, l[25]!, l[26]!, l[27]!]).sum +
       (Wire.words16 [l[28]!, l[29]!, l[30]!, l[31]!]).sum) % 65535 := by
  rw [list_drop20_take12 l h]
  simp only [Wire.words16, List.sum_cons, List.sum_nil, Nat.add_zero, Nat.add_assoc]

private theorem settle_listen_owed {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    (s s1 : Tcp M Bf Rn Rw Ow) (idx : Usize) (b : Bool)
    (h : Tcp.settle_listen mem s idx = ok (b, s1)) :
    s1.owed = s.owed ∧ s1.owed_len = s.owed_len := by
  unfold Tcp.settle_listen at h
  obtain ⟨o, _, h⟩ := bind_ok_inv h
  cases o with
  | none => have e := (Prod.mk.inj (ok_inj h)).2; subst e; exact ⟨rfl, rfl⟩
  | some _ =>
    obtain ⟨bc, _, h⟩ := bind_ok_inv h
    split at h
    · obtain ⟨⟨o1, _⟩, _, h⟩ := bind_ok_inv h
      simp only [uncurry] at h
      cases o1 with
      | none => have e := (Prod.mk.inj (ok_inj h)).2; subst e; exact ⟨rfl, rfl⟩
      | some _ =>
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        have e := (Prod.mk.inj (ok_inj h)).2; subst e; exact ⟨rfl, rfl⟩
    · have e := (Prod.mk.inj (ok_inj h)).2; subst e; exact ⟨rfl, rfl⟩

private theorem tick_row_for_take_owed {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    (s s1 : Tcp M Bf Rn Rw Ow) (idx : Usize) (now : U64) (b : Bool)
    (h : Tcp.tick_row_for_take mem s idx now = ok (b, s1)) :
    s1.owed = s.owed ∧ s1.owed_len = s.owed_len := by
  unfold Tcp.tick_row_for_take at h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
  simp only [uncurry] at h
  obtain ⟨⟨_, _, _, _, _⟩, _, h⟩ := bind_ok_inv h
  simp only [uncurry] at h
  obtain ⟨⟨s_a, _⟩, h1, h⟩ := bind_ok_inv h
  simp only [uncurry] at h
  have h1o : s_a.owed = s.owed ∧ s_a.owed_len = s.owed_len := by
    split at h1
    · obtain ⟨⟨_, s_b⟩, hset, h1⟩ := bind_ok_inv h1
      simp only [uncurry] at h1
      have e := (Prod.mk.inj (ok_inj h1)).1; subst e
      have hse := settle_listen_owed _ _ _ _ hset
      exact hse
    · have e := (Prod.mk.inj (ok_inj h1)).1; subst e; exact ⟨rfl, rfl⟩
  obtain ⟨s_c, h2, h⟩ := bind_ok_inv h
  have h2o : s_c.owed = s.owed ∧ s_c.owed_len = s.owed_len := by
    split at h2 <;> (rw [← ok_inj h2]; exact h1o)
  split at h <;> (have e := (Prod.mk.inj (ok_inj h)).2; subst e; exact h2o)

/-- The selected opening row has not sent its SYN. If the original row
expired at the arrival tick, the new row is the actual lookup for this pair. -/
def TakeSelectedUnsent {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (after : Tcp M Bf Rn Rw Ow) (network : fictionet_proto_tcp.segment.Network)
    (seg : TcpProtoSpec.Segment) (idx0 : Usize) (expired : Bool) : Prop :=
  ∃ idx, (if expired then
    ∃ src dst : U16, seg.header.srcPort = UInt16.ofNat src.val ∧
      seg.header.dstPort = UInt16.ofNat dst.val ∧
      Tcp.find_for mem after network src dst = ok (some idx)
    else idx = idx0) ∧ Tcp.syn_sent_unsent mem after idx = ok true

private theorem take_general_dispatch_core {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    (lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_OwedSliceOwedInst
      mem.coreconvertAsMutSelf_OwedSliceOwedInst)
    (s s' : Tcp M Bf Rn Rw Ow) (rs : List (Option (conn.Conn Bf Rn))) (count : Usize)
    (dgram : fictionet_interface_datagrams.Datagram (Slice U8))
    (network : fictionet_proto_tcp.segment.Network) (specNet : TcpProtoSpec.Network)
    (bytes : Slice U8) (syns : Syns) (ce : Bool) (now : U64) (arrived : Arrived)
    (hsn : specNet = net⟦network⟧)
    (hcnt : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows = ok count)
    (hlen : count.val = rs.length)
    (hrow : ∀ i : Usize, i.val < rs.length →
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows i = ok (rs[i.val]?.join))
    (admitted : UnicastDestination dgram network)
    (hsyns : syns_of dgram = ok syns)
    (htake : Tcp.take_general mem s network bytes syns ce now = ok (arrived, s')) :
    let sClk := if now > s.clock then { s with clock := now } else s
    (∃ e, arrived = .Dropped ∧ s' = sClk ∧ TcpProtoSpec.Received specNet ⟪bytes.val⟫ (.drop e)) ∨
    (∃ seg, TcpProtoSpec.Received specNet ⟪bytes.val⟫ (.accept seg) ∧
        let arr := inArrival(dgram, network, seg)
        let pair := inPair(network, seg)
        (TcpProtoSpec.discardsSyn arr = true →
          arrived = .Ignored ∧ s' = sClk ∧
          TcpProtoSpec.Lookup.Dispatch (rowsRecords rs) pair arr .ignored) ∧
        (TcpProtoSpec.discardsSyn arr = false →
          (arrived = .Untaken →
            (s' = sClk ∨ ∃ idx0 b_exp, idx0.val < rs.length ∧
              Tcp.tick_row_for_take mem sClk idx0 (if now > s.clock then now else s.clock) = ok (b_exp, s')) ∧
            (s.owed_len.val = (lw.view s.owed).length ∨
              ∃ idx0 b_exp, idx0.val < rs.length ∧
                Tcp.tick_row_for_take mem sClk idx0 (if now > s.clock then now else s.clock) =
                  ok (b_exp, s') ∧ TakeSelectedUnsent mem s' network seg idx0 b_exp)) ∧
          (arrived = .Closed →
            (∀ reply, TcpProtoSpec.ClosedOk arr reply →
              TcpProtoSpec.Lookup.Dispatch (rowsRecords rs) pair arr (.closed reply)) ∨
            (∃ idx0 s1, idx0.val < rs.length ∧
              Tcp.tick_row_for_take mem sClk idx0 (if now > s.clock then now else s.clock) = ok (true, s1))) ∧
          (∀ idx, arrived = .Row idx →
            (idx.val < rs.length ∧ ∃ r, rs[idx.val]? = some (some r) ∧
              ((r.state ≠ .Closed ∧ r.state ≠ .Listen ∧
                  TcpProtoSpec.Lookup.Dispatch (rowsRecords rs) pair arr (.tcb pair)) ∨
               (r.state = .Listen ∧
                  TcpProtoSpec.Lookup.Dispatch (rowsRecords rs) pair arr (.listen (rowAwaits r))))) ∨
            (∃ idx0 s1, idx0.val < rs.length ∧
              Tcp.tick_row_for_take mem sClk idx0 (if now > s.clock then now else s.clock) = ok (true, s1))))) := by
  let sClk : Tcp M Bf Rn Rw Ow := if now > s.clock then { s with clock := now } else s
  have hsClk_rows : sClk.rows = s.rows := by dsimp [sClk]; split <;> rfl
  have hsClk_eta : { sClk with rows := s.rows } = sClk := by rw [← hsClk_rows]
  have hsClk_owed : sClk.owed = s.owed := by dsimp [sClk]; split <;> rfl
  have hsClk_len : sClk.owed_len = s.owed_len := by dsimp [sClk]; split <;> rfl
  have hsc : Tcp.step_clock mem s now = ok (if now > s.clock then now else s.clock, sClk) := by
    unfold Tcp.step_clock; by_cases hgt : now > s.clock <;> simp [sClk, hgt]
  have hcnt1 : mem.fictionet_corelayerRowsSelf_RowsConnInst.count sClk.rows = ok count := by
    rw [hsClk_rows]; exact hcnt
  have hrow1 : ∀ i : Usize, i.val < rs.length →
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row sClk.rows i = ok (rs[i.val]?.join) := by
    rw [hsClk_rows]; exact hrow
  unfold Tcp.take_general at htake
  rw [hsc, bind_ok] at htake
  simp only [uncurry_apply_pair] at htake
  cases network <;>
  (dsimp only at hsn ⊢
   subst hsn
   obtain ⟨r, hdec_r, htake⟩ := bind_ok_inv htake
   have hdec_cl := decode_received_rfc_with_options _ bytes r hdec_r
   cases r with
   | Err err =>
     obtain ⟨e, he_rec⟩ := hdec_cl
     obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj htake)
     exact Or.inl ⟨e, e1.symm, e2.symm, he_rec⟩
   | Ok decoded =>
     obtain ⟨seg, hseg_rec, hh, -⟩ := hdec_cl
     obtain ⟨sg, hsg, htake⟩ := bind_ok_inv htake
     obtain ⟨-, -, gfl, -, -, -, -, -⟩ := TcpLayerArrive.seg_of_facts decoded (Slice.len bytes) sg hsg
     have hflags : seg.header.flags = TcpProtoSpec.Flags.ofNat sg.flags.val := by
       rw [hh, gfl]
     obtain ⟨syns', hsyns', hign⟩ := syn_ignored_clean dgram _ sg.flags seg hflags
     rw [hsyns] at hsyns'
     obtain rfl := ok_inj hsyns'
     rw [hign, bind_ok] at htake
     dsimp only at htake ⊢
     refine Or.inr ⟨seg, hseg_rec, ?_, ?_⟩
     · intro hdisc
       rw [hdisc] at htake
       simp only [↓reduceIte] at htake
       obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj htake)
       exact ⟨e1.symm, e2.symm, (ingress_of_unicast dgram _ seg admitted).trans hdisc⟩
     · intro hdisc
       have kept := (ingress_of_unicast dgram _ seg admitted).trans hdisc
       rw [hdisc] at htake
       simp only [Bool.false_eq_true, ↓reduceIte] at htake
       obtain ⟨p_ts, -, htake⟩ := bind_ok_inv htake
       rcases p_ts with ⟨o_ts, seg_ts_p, seg_ts_ecr⟩
       simp only [uncurry_apply_pair] at htake
       rw [find_for_eq_find sClk rs count _ decoded.fields.source_port decoded.fields.destination_port _
         (by unfold ends_of; rfl) hcnt1 hlen hrow1] at htake
       obtain ⟨found, hfind, -⟩ := TcpLayerDispatch.find_dispatch_rfc sClk rs _
         { segment := seg } (by simp [TcpProtoSpec.Lookup.discardsIngress, TcpProtoSpec.discardsBroadcast, TcpProtoSpec.discardsSyn]) count hcnt1 hlen hrow1
       rw [hfind, bind_ok] at htake
       cases found with
       | none =>
         dsimp only at htake
         rw [hsClk_owed, hsClk_len, lw.as_ref, bind_ok] at htake
         split at htake
         · rename_i heq
           obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj htake)
           have hfull : s.owed_len.val = (lw.view s.owed).length := by
             have := congrArg UScalar.val heq
             rwa [Slice.len_val] at this
           rw [hh]
           exact ⟨fun _ => ⟨Or.inl e2.symm, Or.inl hfull⟩,
             fun hcl' => absurd (e1.trans hcl') (by simp),
             fun idx hrow' => absurd (e1.trans hrow') (by simp)⟩
         · obtain ⟨_, _, htake⟩ := bind_ok_inv htake
           obtain ⟨_, _, htake⟩ := bind_ok_inv htake
           obtain ⟨_, _, htake⟩ := bind_ok_inv htake
           obtain ⟨e1, -⟩ := Prod.mk.inj (ok_inj htake)
           rw [hh]
           refine ⟨fun hunt => absurd (e1.trans hunt) (by simp),
             fun _ => Or.inl (fun reply hcl => ?_),
             fun idx hrow' => absurd (e1.trans hrow') (by simp)⟩
           obtain ⟨f2, hf2, hdisp⟩ := TcpLayerDispatch.find_dispatch_rfc sClk rs _ _ kept count hcnt1 hlen hrow1
           rw [hfind] at hf2
           obtain rfl := ok_inj hf2
           exact hdisp reply hcl
       | some idx0 =>
         dsimp only at htake
         suffices hres : Arrived.Row idx0 = arrived ∨
             (arrived = .Untaken ∧ ∃ b_exp,
               Tcp.tick_row_for_take mem sClk idx0 (if now > s.clock then now else s.clock) =
                 ok (b_exp, s') ∧ (s.owed_len.val = (lw.view s.owed).length ∨
                   TakeSelectedUnsent mem s' _ seg idx0 b_exp)) ∨
             (arrived ≠ .Untaken ∧ ∃ s1, Tcp.tick_row_for_take mem sClk idx0 (if now > s.clock then now else s.clock) = ok (true, s1)) by
           obtain ⟨f2, hf2, hdisp⟩ := TcpLayerDispatch.find_dispatch_rfc sClk rs _ _ kept count hcnt1 hlen hrow1
           rw [hfind] at hf2
           obtain rfl := ok_inj hf2
           rw [hh]
           rcases hres with he1 | ⟨rfl, b_exp, htick, cause⟩ | ⟨hne, s1, htick⟩
           · refine ⟨fun hunt => absurd (he1.trans hunt) (by simp),
               fun hcl' => absurd (he1.trans hcl') (by simp),
               fun idx hrow' => Or.inl ?_⟩
             have eidx : idx0 = idx := by
               have := he1.trans hrow'
               injection this
             subst eidx
             exact hdisp
           · refine ⟨fun _ => ⟨Or.inr ⟨idx0, b_exp, hdisp.1, htick⟩, ?_⟩,
               fun h => ?_, fun _ h => ?_⟩
             · rcases cause with full | unsent
               · exact Or.inl full
               · exact Or.inr ⟨idx0, b_exp, hdisp.1, htick, unsent⟩
             · cases h
             · cases h
           · exact ⟨fun hunt => absurd hunt hne,
               fun _ => Or.inr ⟨idx0, s1, hdisp.1, htick⟩,
               fun _ _ => Or.inr ⟨idx0, s1, hdisp.1, htick⟩⟩
         obtain ⟨⟨b_exp, s1⟩, htick, htake⟩ := bind_ok_inv htake
         simp only [uncurry_apply_pair] at htake
         obtain ⟨hs1_owed, hs1_len⟩ := tick_row_for_take_owed sClk s1 idx0 _ b_exp htick
         rw [hsClk_owed] at hs1_owed
         rw [hsClk_len] at hs1_len
         cases b_exp with
         | true =>
           simp only [↓reduceIte] at htake
           obtain ⟨o1, relookup, htake⟩ := bind_ok_inv htake
           cases o1 with
           | none =>
             dsimp only at htake
             rw [hs1_owed, hs1_len, lw.as_ref, bind_ok] at htake
             obtain ⟨_, _, htake⟩ := bind_ok_inv htake
             split at htake
             · rename_i hguard
               simp only [Bool.and_eq_true, decide_eq_true_eq] at hguard
               have hfull : s.owed_len.val = (lw.view s.owed).length := by
                 have := congrArg UScalar.val hguard.1; rwa [Slice.len_val] at this
               obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj htake)
               exact Or.inr (Or.inl ⟨e1.symm, true, by rwa [← e2], Or.inl hfull⟩)
             · obtain ⟨_, _, htake⟩ := bind_ok_inv htake
               obtain ⟨_, _, htake⟩ := bind_ok_inv htake
               obtain ⟨_, _, htake⟩ := bind_ok_inv htake
               exact Or.inr (Or.inr ⟨fun hunt => absurd ((Prod.mk.inj (ok_inj htake)).1.trans hunt) (by simp), s1, htick⟩)
           | some idx =>
             dsimp only at htake
             obtain ⟨_, unsentRun, htake⟩ := bind_ok_inv htake
             split at htake
             · rename_i unsent
               obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj htake)
               refine Or.inr (Or.inl ⟨e1.symm, true, by rwa [← e2], Or.inr ?_⟩)
               rw [← e2]
               refine ⟨idx, ⟨decoded.fields.source_port, decoded.fields.destination_port,
                 by rw [hh], by rw [hh], relookup⟩, ?_⟩
               rwa [unsent] at unsentRun
             rw [hs1_owed, hs1_len, lw.as_ref, bind_ok] at htake
             split at htake
             · rename_i heq
               have hfull : s.owed_len.val = (lw.view s.owed).length := by
                 have := congrArg UScalar.val heq; rwa [Slice.len_val] at this
               obtain ⟨b2, _, htake⟩ := bind_ok_inv htake
               split at htake
               · obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj htake)
                 exact Or.inr (Or.inl ⟨e1.symm, true, by rwa [← e2], Or.inl hfull⟩)
               · obtain ⟨_, _, htake⟩ := bind_ok_inv htake
                 split at htake
                 · obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj htake)
                   exact Or.inr (Or.inl ⟨e1.symm, true, by rwa [← e2], Or.inl hfull⟩)
                 · iterate 5 (obtain ⟨_, _, htake⟩ := bind_ok_inv htake)
                   split at htake
                   · exact Or.inr (Or.inr ⟨fun hunt => absurd ((Prod.mk.inj (ok_inj htake)).1.trans hunt) (by simp), s1, htick⟩)
                   · iterate 2 (obtain ⟨_, _, htake⟩ := bind_ok_inv htake)
                     exact Or.inr (Or.inr ⟨fun hunt => absurd ((Prod.mk.inj (ok_inj htake)).1.trans hunt) (by simp), s1, htick⟩)
             · obtain ⟨_, _, htake⟩ := bind_ok_inv htake
               obtain ⟨_, _, htake⟩ := bind_ok_inv htake
               obtain ⟨_, _, htake⟩ := bind_ok_inv htake
               obtain ⟨_, _, htake⟩ := bind_ok_inv htake
               obtain ⟨_, _, htake⟩ := bind_ok_inv htake
               split at htake
               · exact Or.inr (Or.inr ⟨fun hunt => absurd ((Prod.mk.inj (ok_inj htake)).1.trans hunt) (by simp), s1, htick⟩)
               · obtain ⟨_, _, htake⟩ := bind_ok_inv htake
                 obtain ⟨_, _, htake⟩ := bind_ok_inv htake
                 exact Or.inr (Or.inr ⟨fun hunt => absurd ((Prod.mk.inj (ok_inj htake)).1.trans hunt) (by simp), s1, htick⟩)
         | false =>
           simp only [Bool.false_eq_true, ↓reduceIte] at htake
           obtain ⟨_, unsentRun, htake⟩ := bind_ok_inv htake
           split at htake
           · rename_i unsent
             obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj htake)
             refine Or.inr (Or.inl ⟨e1.symm, false, by rwa [← e2], Or.inr ?_⟩)
             rw [← e2]
             refine ⟨idx0, rfl, ?_⟩
             rwa [unsent] at unsentRun
           rw [hs1_owed, hs1_len, lw.as_ref, bind_ok] at htake
           split at htake
           · rename_i heq
             have hfull : s.owed_len.val = (lw.view s.owed).length := by
               have := congrArg UScalar.val heq; rwa [Slice.len_val] at this
             obtain ⟨b2, _, htake⟩ := bind_ok_inv htake
             split at htake
             · obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj htake)
               exact Or.inr (Or.inl ⟨e1.symm, false, by rwa [← e2], Or.inl hfull⟩)
             · obtain ⟨_, _, htake⟩ := bind_ok_inv htake
               split at htake
               · obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj htake)
                 exact Or.inr (Or.inl ⟨e1.symm, false, by rwa [← e2], Or.inl hfull⟩)
               · iterate 5 (obtain ⟨_, _, htake⟩ := bind_ok_inv htake)
                 left
                 split at htake
                 · exact (Prod.mk.inj (ok_inj htake)).1
                 · iterate 2 (obtain ⟨_, _, htake⟩ := bind_ok_inv htake)
                   exact (Prod.mk.inj (ok_inj htake)).1
           · obtain ⟨_, _, htake⟩ := bind_ok_inv htake
             obtain ⟨_, _, htake⟩ := bind_ok_inv htake
             obtain ⟨_, _, htake⟩ := bind_ok_inv htake
             obtain ⟨_, _, htake⟩ := bind_ok_inv htake
             obtain ⟨_, _, htake⟩ := bind_ok_inv htake
             left
             split at htake
             · exact (Prod.mk.inj (ok_inj htake)).1
             · obtain ⟨_, _, htake⟩ := bind_ok_inv htake
               obtain ⟨_, _, htake⟩ := bind_ok_inv htake
               exact (Prod.mk.inj (ok_inj htake)).1)

private theorem same_ends_true (a b : conn.Ends) (h : same_ends a b = ok true) : a = b := by
  rcases a with ⟨na, la, ra⟩
  rcases b with ⟨nb, lb, rb⟩
  unfold same_ends at h
  split at h
  · simp at h
  rename_i hports
  have hp : la = lb ∧ ra = rb := by
    by_cases h1 : la = lb
    · by_cases h2 : ra = rb
      · exact ⟨h1, h2⟩
      · exfalso; apply hports; simp [h1, h2]
    · exfalso; apply hports; simp [h1]
  obtain ⟨rfl, rfl⟩ := hp
  cases na <;> cases nb <;> simp only [Bool.and_eq_true, decide_eq_true_eq, ok.injEq] at h
  · obtain ⟨h1, h2⟩ := h; subst h1 h2; rfl
  · cases h
  · cases h
  · obtain ⟨h1, h2⟩ := h; subst h1 h2; rfl

private theorem find_loop_established_ends {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    (t : Rw) (rs : List (Option (conn.Conn Bf Rn))) (ends : conn.Ends) (count : Usize)
    (hlen : count.val = rs.length)
    (hrow : ∀ i : Usize, i.val < rs.length →
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row t i = ok (rs[i.val]?.join)) :
    ∀ (n : Nat) (listener at' idx : Usize) (row : conn.Conn Bf Rn),
      count.val - at'.val ≤ n →
      (listener.val < count.val → ∃ lr, rs[listener.val]? = some (some lr) ∧ lr.state = .Listen) →
      Tcp.find_loop mem t ends count listener at' = ok (some idx) →
      rs[idx.val]? = some (some row) →
      row.state = .Established →
      row.ends = ends
  | 0, listener, at', idx, row, hn, hlis, hfl, hidx, hst => by
    have hge : ¬ at' < count := fun hlt => by have : at'.val < count.val := hlt; omega
    unfold Tcp.find_loop at hfl
    simp only [hge, ↓reduceIte] at hfl
    split at hfl
    · rename_i hlt
      obtain rfl := Option.some.inj (ok_inj hfl)
      obtain ⟨lr, hlr, hlr_st⟩ := hlis hlt
      rw [hidx] at hlr; obtain rfl := Option.some.inj (Option.some.inj hlr)
      rw [hst] at hlr_st; cases hlr_st
    · simp at hfl
  | n + 1, listener, at', idx, row, hn, hlis, hfl, hidx, hst => by
    unfold Tcp.find_loop at hfl
    by_cases hlt : at' < count
    · simp only [hlt, ↓reduceIte] at hfl
      have hltv : at'.val < rs.length := by have : at'.val < count.val := hlt; omega
      rw [hrow at' hltv, bind_ok] at hfl
      cases hrs : rs[at'.val]?.join with
      | none =>
        rw [hrs] at hfl
        obtain ⟨at1, hat1, hfl⟩ := bind_ok_inv hfl
        have hat1v := TcpLayerArrive.add_ok _ _ _ hat1
        exact find_loop_established_ends t rs ends count hlen hrow n listener at1 idx row
          (by simp at hat1v; omega) hlis hfl hidx hst
      | some r0 =>
        rw [hrs] at hfl
        obtain ⟨m, hm, hfl⟩ := bind_ok_inv hfl
        cases m with
        | Connection =>
          obtain rfl := Option.some.inj (ok_inj hfl)
          have hr0_eq : r0 = row := by
            rw [hidx] at hrs; simp only [Option.join_some] at hrs; exact Option.some.inj hrs.symm
          subst hr0_eq
          unfold matches_row at hm
          change r0.incarnation.state = .Established at hst
          rw [hst] at hm
          simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at hm
          obtain ⟨b2, hb2, hm⟩ := bind_ok_inv hm
          cases b2 with
          | false => simp at hm
          | true => exact same_ends_true _ _ hb2
        | Listener =>
          obtain ⟨lis1, hlis1, hfl⟩ := bind_ok_inv hfl
          obtain ⟨at1, hat1, hfl⟩ := bind_ok_inv hfl
          have hat1v := TcpLayerArrive.add_ok _ _ _ hat1
          have hr0_st : r0.state = .Listen := by
            obtain ⟨m', hm', -, hmL⟩ := TcpLayerDispatch.matches_row_spec r0 ends
            rw [hm] at hm'
            obtain rfl := ok_inj hm'
            exact (hmL.mp rfl).1
          have hlis1_inv : lis1.val < count.val →
              ∃ lr, rs[lis1.val]? = some (some lr) ∧ lr.state = .Listen := by
            split at hlis1
            · rw [← ok_inj hlis1]; intro _
              cases hq : rs[at'.val]? with
              | none => simp [hq] at hrs
              | some o' =>
                rw [hq] at hrs
                cases o' with
                | none => simp at hrs
                | some r' => simp at hrs; subst hrs; exact ⟨r', rfl, hr0_st⟩
            · rw [← ok_inj hlis1]; exact hlis
          exact find_loop_established_ends t rs ends count hlen hrow n lis1 at1 idx row
            (by simp at hat1v; omega) hlis1_inv hfl hidx hst
        | No =>
          obtain ⟨at1, hat1, hfl⟩ := bind_ok_inv hfl
          have hat1v := TcpLayerArrive.add_ok _ _ _ hat1
          exact find_loop_established_ends t rs ends count hlen hrow n listener at1 idx row
            (by simp at hat1v; omega) hlis hfl hidx hst
    · simp only [hlt, ↓reduceIte] at hfl
      split at hfl
      · rename_i hlt'
        obtain rfl := Option.some.inj (ok_inj hfl)
        obtain ⟨lr, hlr, hlr_st⟩ := hlis hlt'
        rw [hidx] at hlr; obtain rfl := Option.some.inj (Option.some.inj hlr)
        rw [hst] at hlr_st; cases hlr_st
      · simp at hfl

private theorem find_established_ends {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    (s : Tcp M Bf Rn Rw Ow) (rs : List (Option (conn.Conn Bf Rn))) (ends : conn.Ends)
    (count idx : Usize) (row : conn.Conn Bf Rn)
    (hcnt : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows = ok count)
    (hlen : count.val = rs.length)
    (hrow : ∀ i : Usize, i.val < rs.length →
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows i = ok (rs[i.val]?.join))
    (hfind : Tcp.find mem s ends = ok (some idx))
    (hidx : rs[idx.val]? = some (some row))
    (hst : row.state = .Established) :
    row.ends = ends := by
  unfold Tcp.find at hfind
  rw [hcnt, bind_ok] at hfind
  exact find_loop_established_ends s.rows rs ends count hlen hrow count.val count 0#usize idx row
    (by omega) (fun h => by omega) hfind hidx hst

private theorem take_fast_decode_facts (network : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (row_tx_base_sum : U64) (row_tx_max_len : Usize) (pc : U64)
    (w0 seq_wire ack_wire w3 w4 : U32) (i2 i4 i5 : U32) (header_len : Usize)
    (opt_sum hdr_total : U64) (stamps : Option (U32 × U32))
    (h20 : 20 ≤ bytes.length)
    (hlen_le_max : bytes.length ≤ row_tx_max_len.val)
    (hpc : fictionet_proto_tcp.segment.pseudo_const network = ok pc)
    (hml : fictionet_proto_tcp.segment.max_segment_len network = ok row_tx_max_len)
    (hw0 : be32 bytes 0#usize = ok w0)
    (hi2 : w0 >>> 16#i32 = ok i2)
    (hseqw : be32 bytes 4#usize = ok seq_wire)
    (hackw : be32 bytes 8#usize = ok ack_wire)
    (hw3 : be32 bytes 12#usize = ok w3)
    (hi4 : w3 >>> 28#i32 = ok i4)
    (hi5 : w3 >>> 16#i32 = ok i5)
    (hw4 : be32 bytes 16#usize = ok w4)
    (hhlen : UScalar.cast UScalarTy.Usize i4 * 4#usize = ok header_len)
    (hhdr_ok : (((UScalar.cast UScalarTy.Usize i4 = 5#usize || UScalar.cast UScalarTy.Usize i4 = 8#usize) &&
      decide (header_len ≤ Slice.len bytes)) &&
      UScalar.cast UScalarTy.U8 (i5 &&& 255#u32) &&&
        (arrive.SYN ||| arrive.RST ||| arrive.FIN ||| arrive.URG ||| arrive.ECE ||| arrive.CWR ||| arrive.ACK) = arrive.ACK) = true)
    (htxsum : row_tx_base_sum.val = pc.val + (UScalar.cast UScalarTy.U16 (w0 &&& 65535#u32)).val +
      (UScalar.cast UScalarTy.U16 i2).val)
    (paws : Option (U32 × U32) → Result Bool)
    (hopt : (if UScalar.cast UScalarTy.Usize i4 = 8#usize then do
        let o0 ← be32 bytes 20#usize
        let o11 ← be32 bytes 24#usize
        let o2 ← be32 bytes 28#usize
        let i19 ← core.convert.num.FromU64U32.from o0 + core.convert.num.FromU64U32.from o11
        let sum ← i19 + core.convert.num.FromU64U32.from o2
        let (ok_ts, ts) ←
          if o0 = 16844810#u32 then ok (true, some (o11, o2))
          else do
            let i23 ← o0 >>> 16#i32
            if (i23 = 2058#u32) && (UScalar.cast .U16 o2 = 0#u16) then do
              let i25 ← o0 <<< 16#i32
              let i26 ← o11 >>> 16#i32
              let i28 ← o11 <<< 16#i32
              let i29 ← o2 >>> 16#i32
              ok (true, some (i25 ||| i26, i28 ||| i29))
            else ok (false, none)
        let b4 ← paws ts
        ok (ok_ts && !b4, sum, ts)
      else ok (true, 0#u64, none)) = ok (true, opt_sum, stamps))
    (hhdr_tot : (do
        let i19 ← row_tx_base_sum + UScalar.cast UScalarTy.U64 (Slice.len bytes)
        let i21 ← i19 + core.convert.num.FromU64U32.from seq_wire
        let i23 ← i21 + core.convert.num.FromU64U32.from ack_wire
        let i25 ← i23 + core.convert.num.FromU64U32.from w3
        let i27 ← i25 + core.convert.num.FromU64U32.from w4
        i27 + opt_sum) = ok hdr_total) :
    let h := TcpProtoSpec.parseHeader ⟪bytes.val⟫
    bytes.length ≤ TcpProtoSpec.maxSegmentLen (TcpSegmentRfc.netOf network) ∧
    (header_len.val = 20 ∨ header_len.val = 32) ∧
    header_len.val ≤ bytes.length ∧
    h.srcPort = UInt16.ofNat (UScalar.cast UScalarTy.U16 i2).val ∧
    h.dstPort = UInt16.ofNat (UScalar.cast UScalarTy.U16 (w0 &&& 65535#u32)).val ∧
    h.dataOffset = header_len.val / 4 ∧
    h.flags.syn = false ∧
    (∃ os, TcpProtoSpec.parseOptions (TcpProtoSpec.optionArea ⟪bytes.val⟫) = .ok os) ∧
    (∀ sum, fictionet_codec.checksum.Internet.of_total hdr_total = ok sum →
      CodecMeaning.Holds sum (TcpSegmentRfc.pseudoBytes network bytes.length ++ bytes.val.take header_len.val)) := by
  intro h
  have hmlv : row_tx_max_len.val = TcpProtoSpec.maxSegmentLen (TcpSegmentRfc.netOf network) := by
    cases network <;> simp [fictionet_proto_tcp.segment.max_segment_len] at hml <;>
      rw [← hml] <;> simp [TcpSegmentRfc.netOf, TcpProtoSpec.maxSegmentLen]
  have hmax : bytes.length ≤ TcpProtoSpec.maxSegmentLen (TcpSegmentRfc.netOf network) := by
    rw [← hmlv]; exact hlen_le_max
  have hmx65 : bytes.length ≤ 65535 := by
    have : TcpProtoSpec.maxSegmentLen (TcpSegmentRfc.netOf network) ≤ 65535 := by
      cases network <;> simp [TcpSegmentRfc.netOf, TcpProtoSpec.maxSegmentLen]
    omega
  obtain ⟨-, hw0v, hw0m⟩ := be32_facts bytes 0#usize 0 rfl w0 hw0
  obtain ⟨-, hsqv, hsqm⟩ := be32_facts bytes 4#usize 4 rfl seq_wire hseqw
  obtain ⟨-, hakv, hakm⟩ := be32_facts bytes 8#usize 8 rfl ack_wire hackw
  obtain ⟨-, hw3v, hw3m⟩ := be32_facts bytes 12#usize 12 rfl w3 hw3
  obtain ⟨-, hw4v, hw4m⟩ := be32_facts bytes 16#usize 16 rfl w4 hw4
  simp only [Nat.reduceAdd] at hw0v hw0m hsqv hsqm hakv hakm hw3v hw3m hw4v hw4m
  have hfrom32 : ∀ x : U32, (core.convert.num.FromU64U32.from x).val = x.val := fun x =>
    core.convert.num.FromU64U32.from_val_eq x
  have hpow32 : 4294967296 ≤ 2 ^ System.Platform.numBits := by
    rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> norm_num
  have hb_lt : ∀ k : Nat, (bytes.val[k]! : U8).val < 256 := fun k => by
    have := (bytes.val[k]! : U8).hBounds; simpa using this
  have h20' : 20 ≤ bytes.val.length := h20
  have hi2v : i2.val = bytes.val[0]!.val * 256 + bytes.val[1]!.val := by
    have := TcpLayerSegmentOut.shr32_ok w0 16#i32 16 rfl (by decide) i2 hi2
    rw [show (2 : Nat) ^ 16 = 65536 by decide] at this
    rw [this, hw0v]; have := hb_lt 0; have := hb_lt 1; have := hb_lt 2; have := hb_lt 3; omega
  have hspv : (UScalar.cast UScalarTy.U16 i2).val = bytes.val[0]!.val * 256 + bytes.val[1]!.val := by
    rw [UScalar.cast_val_eq, hi2v]; simp only [UScalarTy.numBits]
    have := hb_lt 0; have := hb_lt 1; exact Nat.mod_eq_of_lt (by omega)
  have hdpv : (UScalar.cast UScalarTy.U16 (w0 &&& 65535#u32)).val = bytes.val[2]!.val * 256 + bytes.val[3]!.val := by
    rw [UScalar.cast_val_eq, UScalar.val_and]
    change (w0.val &&& (2 ^ 16 - 1)) % 65536 = _
    rw [Nat.and_two_pow_sub_one_eq_mod, hw0v, show (2 : Nat) ^ 16 = 65536 by decide]
    have := hb_lt 0; have := hb_lt 1; have := hb_lt 2; have := hb_lt 3; omega
  have hi4v : i4.val = bytes.val[12]!.val / 16 := by
    have := TcpLayerSegmentOut.shr32_ok w3 28#i32 28 rfl (by decide) i4 hi4
    rw [show (2 : Nat) ^ 28 = 268435456 by decide] at this
    rw [this, hw3v]; have := hb_lt 12; have := hb_lt 13; have := hb_lt 14; have := hb_lt 15; omega
  have hdo_val : (UScalar.cast UScalarTy.Usize i4).val = bytes.val[12]!.val / 16 := by
    rw [UScalar.cast_val_eq, hi4v]; simp only [UScalarTy.numBits]
    have := hb_lt 12; exact Nat.mod_eq_of_lt (by omega)
  have hi5v : i5.val = bytes.val[12]!.val * 256 + bytes.val[13]!.val := by
    have := TcpLayerSegmentOut.shr32_ok w3 16#i32 16 rfl (by decide) i5 hi5
    rw [show (2 : Nat) ^ 16 = 65536 by decide] at this
    rw [this, hw3v]; have := hb_lt 12; have := hb_lt 13; have := hb_lt 14; have := hb_lt 15; omega
  have hflv : (UScalar.cast UScalarTy.U8 (i5 &&& 255#u32)).val = bytes.val[13]!.val := by
    rw [UScalar.cast_val_eq, UScalar.val_and]
    change (i5.val &&& (2 ^ 8 - 1)) % 256 = _
    rw [Nat.and_two_pow_sub_one_eq_mod, hi5v, show (2 : Nat) ^ 8 = 256 by decide]
    have := hb_lt 12; have := hb_lt 13; omega
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hhdr_ok
  obtain ⟨⟨hdo_cases, hhl_le⟩, hfl_eq⟩ := hhdr_ok
  have hhl_val : header_len.val = (UScalar.cast UScalarTy.Usize i4).val * 4 := by
    have := TcpLayerArrive.mul_ok _ _ _ hhlen; simpa using this
  have hhl_le_len : header_len.val ≤ bytes.length := by
    simpa [Slice.len_val, TcpLayerArrive.uscalar_le_iff] using hhl_le
  have hhl_cases : header_len.val = 20 ∨ header_len.val = 32 := by
    rcases hdo_cases with h5 | h8
    · left; rw [hhl_val, h5]; rfl
    · right; rw [hhl_val, h8]; rfl
  have hsrc : h.srcPort = UInt16.ofNat (UScalar.cast UScalarTy.U16 i2).val := by
    simp only [h, TcpProtoSpec.parseHeader, hspv]
    have := TcpSegmentRfc.be16At_tb bytes.val 0 (by omega)
    simpa [TcpSegmentRfc.tb] using congrArg UInt16.ofNat this
  have hdst : h.dstPort = UInt16.ofNat (UScalar.cast UScalarTy.U16 (w0 &&& 65535#u32)).val := by
    simp only [h, TcpProtoSpec.parseHeader, hdpv]
    have := TcpSegmentRfc.be16At_tb bytes.val 2 (by omega)
    simpa [TcpSegmentRfc.tb] using congrArg UInt16.ofNat this
  have hdo_eq : h.dataOffset = header_len.val / 4 := by
    simp only [h, TcpProtoSpec.parseHeader, hhl_val]
    have := TcpSegmentRfc.byteAt_tb bytes.val 12 (by omega)
    simp only [TcpSegmentRfc.tb] at this
    rw [this, ← hdo_val]; omega
  have hsyn_false : h.flags.syn = false := by
    have hfl_b := congrArg UScalar.val hfl_eq
    rw [UScalar.val_and, hflv] at hfl_b
    have hmask : (arrive.SYN ||| arrive.RST ||| arrive.FIN ||| arrive.URG ||| arrive.ECE ||| arrive.CWR ||| arrive.ACK).val = 247 := by
      simp [arrive.SYN, arrive.RST, arrive.FIN, arrive.URG, arrive.ECE, arrive.CWR, arrive.ACK, UScalar.val_or]
    have hack16 : arrive.ACK.val = 16 := by simp [arrive.ACK]
    rw [hmask, hack16] at hfl_b
    have htb : bytes.val[13]!.val.testBit 1 = false := by
      have := congrArg (fun n => n.testBit 1) hfl_b
      rw [Nat.testBit_and, show Nat.testBit 247 1 = true by decide,
        show Nat.testBit 16 1 = false by decide] at this
      simpa using this
    simp only [h, TcpProtoSpec.parseHeader, TcpProtoSpec.Flags.ofNat]
    have := TcpSegmentRfc.byteAt_tb bytes.val 13 (by omega)
    simp only [TcpSegmentRfc.tb] at this
    rw [this]; exact htb
  -- Option parsing and option checksum sum mod 65535.
  have hopt_facts : (∃ os, TcpProtoSpec.parseOptions (TcpProtoSpec.optionArea ⟪bytes.val⟫) = .ok os) ∧
      opt_sum.val % 65535 = (Wire.words16 ((bytes.val.drop 20).take (header_len.val - 20))).sum % 65535 := by
    have harea : TcpProtoSpec.optionArea ⟪bytes.val⟫ =
        ⟪(bytes.val.drop 20).take (header_len.val - 20)⟫ := by
      unfold TcpProtoSpec.optionArea TcpProtoSpec.headerLen TcpProtoSpec.fixedHeaderLen
      have hdo' : TcpProtoSpec.byteAt ⟪bytes.val⟫ 12 / 16 = header_len.val / 4 := hdo_eq
      rw [hdo']
      have h4d : 4 * (header_len.val / 4) = header_len.val := by rcases hhl_cases with e | e <;> omega
      rw [h4d, List.map_take, List.map_drop]
    rw [harea]
    rcases hdo_cases with h5 | h8
    · have hne8 : (UScalar.cast UScalarTy.Usize i4 = 8#usize) = false := by
        rw [h5]; decide
      simp only [hne8, Bool.false_eq_true, ↓reduceIte] at hopt
      obtain ⟨-, rfl, -⟩ := Prod.mk.inj (ok_inj hopt)
      have hhl20 : header_len.val = 20 := by rw [hhl_val, h5]; rfl
      rw [hhl20]
      exact ⟨⟨[], by simp [TcpProtoSpec.parseOptions]⟩, by simp [Wire.words16]⟩
    · simp only [h8, ↓reduceIte] at hopt
      have hhl32 : header_len.val = 32 := by rw [hhl_val, h8]; rfl
      rw [hhl32]
      have h32 : 32 ≤ bytes.val.length := by show 32 ≤ bytes.length; omega
      obtain ⟨o0, ho0, hopt⟩ := bind_ok_inv hopt
      obtain ⟨o11, ho11, hopt⟩ := bind_ok_inv hopt
      obtain ⟨o2, ho2, hopt⟩ := bind_ok_inv hopt
      obtain ⟨i19, hi19, hopt⟩ := bind_ok_inv hopt
      obtain ⟨sum0, hsum0, hopt⟩ := bind_ok_inv hopt
      obtain ⟨⟨ok_ts, ts⟩, hots, hopt⟩ := bind_ok_inv hopt
      simp only [uncurry_apply_pair] at hopt
      obtain ⟨b4, -, hopt⟩ := bind_ok_inv hopt
      obtain ⟨hok_b4, rfl, -⟩ := Prod.mk.inj (ok_inj hopt)
      have hok_true : ok_ts = true := (Bool.and_eq_true _ _).mp hok_b4 |>.1
      subst hok_true
      obtain ⟨-, ho0v, ho0m⟩ := be32_facts bytes 20#usize 20 rfl o0 ho0
      obtain ⟨-, ho11v, ho11m⟩ := be32_facts bytes 24#usize 24 rfl o11 ho11
      obtain ⟨-, ho2v, ho2m⟩ := be32_facts bytes 28#usize 28 rfl o2 ho2
      simp only [Nat.reduceAdd] at ho0v ho0m ho11v ho11m ho2v ho2m
      have hsum_mod : opt_sum.val % 65535 = (Wire.words16 ((bytes.val.drop 20).take 12)).sum % 65535 := by
        rw [words16_take12_mod bytes.val h32, TcpLayerArrive.add_ok _ _ _ hsum0,
          TcpLayerArrive.add_ok _ _ _ hi19, hfrom32, hfrom32, hfrom32]
        exact TcpLayerSegmentOut.add_mod3 ho0m.symm ho11m.symm ho2m.symm
      rw [list_drop20_take12 bytes.val h32]
      have hb20 := hb_lt 20; have hb21 := hb_lt 21; have hb22 := hb_lt 22; have hb23 := hb_lt 23
      have hb28 := hb_lt 28; have hb29 := hb_lt 29; have hb30 := hb_lt 30; have hb31 := hb_lt 31
      split at hots
      · rename_i heq0
        have ho0_c : o0.val = 16844810 := by rw [heq0]; rfl
        have h0 : bytes.val[20]!.val = 1 := by omega
        have h1 : bytes.val[21]!.val = 1 := by omega
        have h2 : bytes.val[22]!.val = 8 := by omega
        have h3 : bytes.val[23]!.val = 10 := by omega
        refine ⟨?_, by rw [← list_drop20_take12 bytes.val h32]; exact hsum_mod⟩
        simp only [List.map_cons, List.map_nil, h0, h1, h2, h3]
        exact parseOptions_nop_nop_ts _ _ _ _ _ _ _ _
      · obtain ⟨i21, hi21, hots⟩ := bind_ok_inv hots
        split at hots
        · rename_i hc2
          obtain ⟨i23, _, hots⟩ := bind_ok_inv hots
          obtain ⟨i24, _, hots⟩ := bind_ok_inv hots
          obtain ⟨i26, _, hots⟩ := bind_ok_inv hots
          obtain ⟨i27, _, hots⟩ := bind_ok_inv hots
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc2
          have hi21v := TcpLayerSegmentOut.shr32_ok o0 16#i32 16 rfl (by decide) i21 hi21
          rw [show (2 : Nat) ^ 16 = 65536 by decide] at hi21v
          have hc2a : i21.val = 2058 := by rw [hc2.1]; rfl
          have hc2b : (UScalar.cast UScalarTy.U16 o2).val = 0 := by rw [hc2.2]; rfl
          rw [UScalar.cast_val_eq] at hc2b; simp only [UScalarTy.numBits] at hc2b
          rw [show (2 : Nat) ^ 16 = 65536 by decide] at hc2b
          have h0 : bytes.val[20]!.val = 8 := by omega
          have h1 : bytes.val[21]!.val = 10 := by omega
          have h10 : bytes.val[30]!.val = 0 := by omega
          have h11 : bytes.val[31]!.val = 0 := by omega
          refine ⟨?_, by rw [← list_drop20_take12 bytes.val h32]; exact hsum_mod⟩
          simp only [List.map_cons, List.map_nil, h0, h1, h10, h11]
          exact parseOptions_ts_eol_eol _ _ _ _ _ _ _ _
        · simp at hots
  -- Header total checksum `Holds`.
  have hhdr_holds : ∀ sum, fictionet_codec.checksum.Internet.of_total hdr_total = ok sum →
      CodecMeaning.Holds sum (TcpSegmentRfc.pseudoBytes network bytes.length ++ bytes.val.take header_len.val) := by
    intro sum hsum
    obtain ⟨i19, hi19, hhdr_tot⟩ := bind_ok_inv hhdr_tot
    obtain ⟨i21, hi21, hhdr_tot⟩ := bind_ok_inv hhdr_tot
    obtain ⟨i23, hi23, hhdr_tot⟩ := bind_ok_inv hhdr_tot
    obtain ⟨i25, hi25, hhdr_tot⟩ := bind_ok_inv hhdr_tot
    obtain ⟨i27, hi27, hhdr_tot⟩ := bind_ok_inv hhdr_tot
    have htotv : hdr_total.val = (pc.val + bytes.length) +
        (((UScalar.cast UScalarTy.U16 (w0 &&& 65535#u32)).val + (UScalar.cast UScalarTy.U16 i2).val) +
          seq_wire.val + ack_wire.val + w3.val + w4.val) + opt_sum.val := by
      have : ∀ x : Usize, (UScalar.cast UScalarTy.U64 x).val = x.val := TcpLayerArrive.cast_usize_u64
      rw [TcpLayerArrive.add_ok _ _ _ hhdr_tot, TcpLayerArrive.add_ok _ _ _ hi27,
        TcpLayerArrive.add_ok _ _ _ hi25, TcpLayerArrive.add_ok _ _ _ hi23,
        TcpLayerArrive.add_ok _ _ _ hi21, TcpLayerArrive.add_ok _ _ _ hi19,
        htxsum, this, Slice.len_val, hfrom32, hfrom32, hfrom32, hfrom32]
      omega
    obtain ⟨ps, hps, hps_mod, hps_ge, hps_wge, -⟩ := ok_of_spec
      (TcpSegmentRfc.pseudo_sum_spec network (Slice.len bytes) (by simp only [Slice.len_val]; omega))
    have hps_val : ps.val = pc.val + bytes.length := by
      unfold fictionet_proto_tcp.segment.pseudo_sum at hps
      rw [hpc, bind_ok] at hps; simp only [lift, bind_ok] at hps
      rw [TcpLayerArrive.add_ok _ _ _ hps, TcpLayerArrive.cast_usize_u64, Slice.len_val]
    rw [Slice.len_val] at hps_mod hps_wge
    rw [hps_val] at hps_mod hps_ge
    have hw0_sp_dp : ((UScalar.cast UScalarTy.U16 (w0 &&& 65535#u32)).val + (UScalar.cast UScalarTy.U16 i2).val) % 65535 =
        (Wire.words16 [bytes.val[0]!, bytes.val[1]!, bytes.val[2]!, bytes.val[3]!]).sum % 65535 := by
      rw [hdpv, hspv]; simp only [Wire.words16, List.sum_cons, List.sum_nil, Nat.add_zero]
      exact congrArg (· % 65535) (Nat.add_comm _ _)
    have h20_mod : ((UScalar.cast UScalarTy.U16 (w0 &&& 65535#u32)).val + (UScalar.cast UScalarTy.U16 i2).val +
        seq_wire.val + ack_wire.val + w3.val + w4.val) % 65535 =
        (Wire.words16 (bytes.val.take 20)).sum % 65535 := by
      rw [words16_take20_mod bytes.val h20']
      exact TcpLayerSegmentOut.add_mod2
        (TcpLayerSegmentOut.add_mod2
          (TcpLayerSegmentOut.add_mod2
            (TcpLayerSegmentOut.add_mod2 hw0_sp_dp hsqm.symm) hakm.symm) hw3m.symm) hw4m.symm
    have htake_split : bytes.val.take header_len.val =
        bytes.val.take 20 ++ (bytes.val.drop 20).take (header_len.val - 20) := by
      rcases hhl_cases with e | e
      · rw [e]; simp
      · rw [e]
        conv_lhs => rw [← List.take_append_drop 20 (bytes.val.take 32)]
        rw [List.take_take, List.drop_take]; simp
    have htake_len : (bytes.val.take header_len.val).length = header_len.val := by
      simp [List.length_take]; omega
    have hmod_all : hdr_total.val % 65535 =
        (Wire.words16 (TcpSegmentRfc.pseudoBytes network bytes.length ++ bytes.val.take header_len.val)).sum % 65535 := by
      rw [Wire.words16_sum_append _ _ (TcpSegmentRfc.pseudoBytes_even _ _), htake_split,
        Wire.words16_sum_append _ _ (by simp [List.length_take]; omega), ← Nat.add_assoc, htotv]
      exact TcpLayerSegmentOut.add_mod3 hps_mod h20_mod hopt_facts.2
    have hpos_all : 0 < (Wire.words16 (TcpSegmentRfc.pseudoBytes network bytes.length ++ bytes.val.take header_len.val)).sum := by
      rw [Wire.words16_sum_append _ _ (TcpSegmentRfc.pseudoBytes_even _ _)]; omega
    obtain ⟨t, ht, hth⟩ := ok_of_spec (CodecMeaning.holds_of_total hdr_total
      (TcpSegmentRfc.pseudoBytes network bytes.length ++ bytes.val.take header_len.val)
      (by rw [List.length_append, htake_len]
          have := TcpSegmentRfc.pseudoBytes_even network bytes.length
          rcases hhl_cases with e | e <;> omega)
      (CodecMeaning.foldCarries_congr hmod_all (by omega)))
    rw [hsum] at ht; rw [ok_inj ht]; exact hth
  exact ⟨hmax, hhl_cases, hhl_le_len, hsrc, hdst, hdo_eq, hsyn_false, hopt_facts.1, hhdr_holds⟩

private theorem take_fast_from_general {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    (lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_OwedSliceOwedInst
      mem.coreconvertAsMutSelf_OwedSliceOwedInst)
    (s s' : Tcp M Bf Rn Rw Ow) (rs : List (Option (conn.Conn Bf Rn))) (count : Usize)
    (dgram : fictionet_interface_datagrams.Datagram (Slice U8))
    (network : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns) (now : U64)
    (arrived : Arrived)
    (hcnt : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows = ok count)
    (hlen : count.val = rs.length)
    (hrow : ∀ i : Usize, i.val < rs.length →
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows i = ok (rs[i.val]?.join))
    (admitted : UnicastDestination dgram network)
    (hsyns : syns_of dgram = ok syns)
    (hg : Tcp.take_general mem (if now > s.clock then { s with clock := now } else s)
      network bytes syns false (if now > s.clock then now else s.clock) = ok (arrived, s')) :
    let sClk := if now > s.clock then { s with clock := now } else s
    (∃ e, arrived = .Dropped ∧
        (s' = sClk ∨ ∃ idx r back st',
          idx.val < rs.length ∧ rs[idx.val]? = some (some r) ∧
          mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows idx = ok (some r, back) ∧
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
            (s' = sClk ∨ ∃ idx0 b_exp, idx0.val < rs.length ∧
              Tcp.tick_row_for_take mem sClk idx0 (if now > s.clock then now else s.clock) = ok (b_exp, s')) ∧
            (s.owed_len.val = (lw.view s.owed).length ∨
              ∃ idx0 b_exp, idx0.val < rs.length ∧
                Tcp.tick_row_for_take mem sClk idx0 (if now > s.clock then now else s.clock) =
                  ok (b_exp, s') ∧ TakeSelectedUnsent mem s' network seg idx0 b_exp)) ∧
          (arrived = .Closed →
            (∀ reply, TcpProtoSpec.ClosedOk arr reply →
              TcpProtoSpec.Lookup.Dispatch (rowsRecords rs) pair arr (.closed reply)) ∨
            (∃ idx0 s1, idx0.val < rs.length ∧
              Tcp.tick_row_for_take mem sClk idx0 (if now > s.clock then now else s.clock) = ok (true, s1))) ∧
          (∀ idx, arrived = .Row idx →
            (idx.val < rs.length ∧ ∃ r, rs[idx.val]? = some (some r) ∧
              ((r.state ≠ .Closed ∧ r.state ≠ .Listen ∧
                  TcpProtoSpec.Lookup.Dispatch (rowsRecords rs) pair arr (.tcb pair)) ∨
               (r.state = .Listen ∧
                  TcpProtoSpec.Lookup.Dispatch (rowsRecords rs) pair arr (.listen (rowAwaits r))))) ∨
            (∃ idx0 s1, idx0.val < rs.length ∧
              Tcp.tick_row_for_take mem sClk idx0 (if now > s.clock then now else s.clock) = ok (true, s1))))) := by
  have htg_clk : Tcp.take_general mem (if now > s.clock then { s with clock := now } else s)
      network bytes syns false (if now > s.clock then now else s.clock) =
      Tcp.take_general mem s network bytes syns false now := by
    unfold Tcp.take_general Tcp.step_clock
    by_cases hgt : now > s.clock
    · simp only [hgt, ↓reduceIte, bind_ok]
      have hnot : ¬ (now > now) := by intro h; exact Nat.lt_irrefl _ h
      simp [hnot]
    · simp [hgt]
  rw [htg_clk] at hg
  cases network with
  | V4 ns nd =>
    rcases take_general_dispatch_core lw s s' rs count dgram (.V4 ns nd) _ bytes syns false now arrived
        rfl hcnt hlen hrow admitted hsyns hg with ⟨e, h1, h2, h3⟩ | hres
    · exact Or.inl ⟨e, h1, Or.inl h2, h3⟩
    · exact Or.inr hres
  | V6 ns nd =>
    rcases take_general_dispatch_core lw s s' rs count dgram (.V6 ns nd) _ bytes syns false now arrived
        rfl hcnt hlen hrow admitted hsyns hg with ⟨e, h1, h2, h3⟩ | hres
    · exact Or.inl ⟨e, h1, Or.inl h2, h3⟩
    · exact Or.inr hres

private theorem take_fast_finish_bad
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

private theorem take_fast_finish_good {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    (lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_OwedSliceOwedInst
      mem.coreconvertAsMutSelf_OwedSliceOwedInst)
    (s s' : Tcp M Bf Rn Rw Ow) (rs : List (Option (conn.Conn Bf Rn))) (count : Usize)
    (dgram : fictionet_interface_datagrams.Datagram (Slice U8))
    (network : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (now : U64)
    (arrived : Arrived) (idx : Usize) (sp dp : U16) (ends : conn.Ends)
    (header_len : Usize) (os : List TcpProtoSpec.TcpOption)
    (hcnt1 : mem.fictionet_corelayerRowsSelf_RowsConnInst.count
      (if now > s.clock then { s with clock := now } else s).rows = ok count)
    (hlen : count.val = rs.length)
    (hrow1 : ∀ i : Usize, i.val < rs.length →
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row
        (if now > s.clock then { s with clock := now } else s).rows i = ok (rs[i.val]?.join))
    (hends : ends_of network sp dp = ok ends)
    (admitted : UnicastDestination dgram network)
    (ho : Tcp.find mem (if now > s.clock then { s with clock := now } else s) ends = ok (some idx))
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
    let sClk := if now > s.clock then { s with clock := now } else s
    (∃ e, arrived = .Dropped ∧
        (s' = sClk ∨ ∃ idx r back st',
          idx.val < rs.length ∧ rs[idx.val]? = some (some r) ∧
          mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows idx = ok (some r, back) ∧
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
            (s' = sClk ∨ ∃ idx0 b_exp, idx0.val < rs.length ∧
              Tcp.tick_row_for_take mem sClk idx0 (if now > s.clock then now else s.clock) = ok (b_exp, s')) ∧
            (s.owed_len.val = (lw.view s.owed).length ∨
              ∃ idx0 b_exp, idx0.val < rs.length ∧
                Tcp.tick_row_for_take mem sClk idx0 (if now > s.clock then now else s.clock) =
                  ok (b_exp, s') ∧ TakeSelectedUnsent mem s' network seg idx0 b_exp)) ∧
          (arrived = .Closed →
            (∀ reply, TcpProtoSpec.ClosedOk arr reply →
              TcpProtoSpec.Lookup.Dispatch (rowsRecords rs) pair arr (.closed reply)) ∨
            (∃ idx0 s1, idx0.val < rs.length ∧
              Tcp.tick_row_for_take mem sClk idx0 (if now > s.clock then now else s.clock) = ok (true, s1))) ∧
          (∀ idx, arrived = .Row idx →
            (idx.val < rs.length ∧ ∃ r, rs[idx.val]? = some (some r) ∧
              ((r.state ≠ .Closed ∧ r.state ≠ .Listen ∧
                  TcpProtoSpec.Lookup.Dispatch (rowsRecords rs) pair arr (.tcb pair)) ∨
               (r.state = .Listen ∧
                  TcpProtoSpec.Lookup.Dispatch (rowsRecords rs) pair arr (.listen (rowAwaits r))))) ∨
            (∃ idx0 s1, idx0.val < rs.length ∧
              Tcp.tick_row_for_take mem sClk idx0 (if now > s.clock then now else s.clock) = ok (true, s1))))) := by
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
  obtain ⟨f2, hf2, hdisp⟩ := TcpLayerDispatch.find_dispatch_rfc
    (if now > s.clock then { s with clock := now } else s) rs ends
    inArrival(dgram, network, seg0)
    ((ingress_of_unicast dgram network seg0 admitted).trans hdisc_false) count hcnt1 hlen hrow1
  rw [ho] at hf2; obtain rfl := ok_inj hf2
  dsimp only at hdisp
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

private theorem take_fast_opt_4tuple (bytes : Slice U8) (doff : Usize)
    (agreed : conn.Agreed) (paws : Option (U32 × U32) → Result Bool)
    (ag : conn.Agreed) (opt_ok : Bool) (opt_sum : U64) (stamps : Option (U32 × U32))
    (hopt : (if doff = 8#usize then do
        let o0 ← be32 bytes 20#usize
        let o11 ← be32 bytes 24#usize
        let o2 ← be32 bytes 28#usize
        let i20 ← core.convert.num.FromU64U32.from o0 + core.convert.num.FromU64U32.from o11
        let sum ← i20 + core.convert.num.FromU64U32.from o2
        let (ok_ts, ts) ←
          if o0 = 16844810#u32 then ok (true, some (o11, o2))
          else do
            let i22 ← o0 >>> 16#i32
            if (i22 = 2058#u32) && (UScalar.cast .U16 o2 = 0#u16) then do
              let i24 ← o0 <<< 16#i32
              let i25 ← o11 >>> 16#i32
              let i27 ← o11 <<< 16#i32
              let i28 ← o2 >>> 16#i32
              ok (true, some (i24 ||| i25, i27 ||| i28))
            else ok (false, none)
        let b4 ← paws ts
        let (b5, i22, o3) ←
          if ok_ts then do
            let b6 ← if b4 then ok false else ok true
            ok (b6, sum, ts)
          else ok (false, sum, ts)
        ok (agreed, b5, i22, o3)
      else do
        let (s1, b4) ← match agreed.stamps with
          | conn.Stamps.Off => ok (conn.Stamps.Off, true)
          | conn.Stamps.On => ok (conn.Stamps.On, false)
        ok ({ agreed with stamps := s1 }, b4, 0#u64, none)) = ok (ag, opt_ok, opt_sum, stamps)) :
    ag = agreed ∧
    (opt_ok = true →
      (if doff = 8#usize then do
        let o0 ← be32 bytes 20#usize
        let o11 ← be32 bytes 24#usize
        let o2 ← be32 bytes 28#usize
        let i19 ← core.convert.num.FromU64U32.from o0 + core.convert.num.FromU64U32.from o11
        let sum ← i19 + core.convert.num.FromU64U32.from o2
        let (ok_ts, ts) ←
          if o0 = 16844810#u32 then ok (true, some (o11, o2))
          else do
            let i23 ← o0 >>> 16#i32
            if (i23 = 2058#u32) && (UScalar.cast .U16 o2 = 0#u16) then do
              let i25 ← o0 <<< 16#i32
              let i26 ← o11 >>> 16#i32
              let i28 ← o11 <<< 16#i32
              let i29 ← o2 >>> 16#i32
              ok (true, some (i25 ||| i26, i28 ||| i29))
            else ok (false, none)
        let b4 ← paws ts
        ok (ok_ts && !b4, sum, ts)
      else ok (true, 0#u64, none)) = ok (true, opt_sum, stamps)) := by
  by_cases hdo8 : doff = 8#usize
  · simp only [hdo8, ↓reduceIte] at hopt ⊢
    obtain ⟨o0, ho0, hopt⟩ := bind_ok_inv hopt
    obtain ⟨o11, ho11, hopt⟩ := bind_ok_inv hopt
    obtain ⟨o2, ho2, hopt⟩ := bind_ok_inv hopt
    obtain ⟨i20, hi20, hopt⟩ := bind_ok_inv hopt
    obtain ⟨sum, hsum, hopt⟩ := bind_ok_inv hopt
    obtain ⟨⟨ok_ts, ts⟩, hots, hopt⟩ := bind_ok_inv hopt
    obtain ⟨b4, hb4, hopt⟩ := bind_ok_inv hopt
    obtain ⟨⟨b5, i22, o3⟩, hb5, hopt⟩ := bind_ok_inv hopt
    have he := ok_inj hopt
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl, rfl⟩ := he
    refine ⟨rfl, fun htrue => ?_⟩
    rw [ho0, bind_ok, ho11, bind_ok, ho2, bind_ok, hi20, bind_ok, hsum, bind_ok, hots, bind_ok]
    simp only [uncurry_apply_pair]
    rw [hb4, bind_ok]
    subst htrue
    cases ok_ts <;> cases b4 <;> simp at hb5
    obtain ⟨rfl, rfl, rfl⟩ := hb5; rfl
  · simp only [hdo8, ↓reduceIte] at hopt ⊢
    obtain ⟨⟨st_s, b4⟩, hst_s, hopt⟩ := bind_ok_inv hopt
    have hst_eq : st_s = agreed.stamps := by
      cases hst : agreed.stamps <;> rw [hst] at hst_s <;> exact (Prod.mk.inj (ok_inj hst_s)).1.symm
    have he := ok_inj hopt
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl, rfl⟩ := he
    exact ⟨by rw [hst_eq], fun _ => rfl⟩

/-- Whole-host `Tcp.take` against `rfc/tcp` (`Received`, `discardsSyn`,
`Lookup.Dispatch`, and `ClosedOk`):
* An untaken arrival either met a full owed queue or found a selected
  SYN-SENT row whose SYN has not gone. The clock and any due row tick are read back.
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
    or a listener with no matching TCB (`Lookup.Dispatch ... (.listen l)`). -/
theorem take_dispatch_rfc {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    (lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_OwedSliceOwedInst
      mem.coreconvertAsMutSelf_OwedSliceOwedInst)
    (s s' : Tcp M Bf Rn Rw Ow) (rs : List (Option (conn.Conn Bf Rn))) (count : Usize)
    (dgram : fictionet_interface_datagrams.Datagram (Slice U8))
    (network : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns) (now : U64)
    (arrived : Arrived)
    (hcnt : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows = ok count)
    (hlen : count.val = rs.length)
    (hrow : ∀ i : Usize, i.val < rs.length →
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows i = ok (rs[i.val]?.join))
    (hrm : ∀ i : Usize, i.val < rs.length →
      ∃ back, mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows i = ok (rs[i.val]?.join, back) ∧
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
    let sClk := if now > s.clock then { s with clock := now } else s
    (∃ e, arrived = .Dropped ∧
        (s' = sClk ∨ ∃ idx r back st',
          idx.val < rs.length ∧ rs[idx.val]? = some (some r) ∧
          mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows idx = ok (some r, back) ∧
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
            (s' = sClk ∨ ∃ idx0 b_exp, idx0.val < rs.length ∧
              Tcp.tick_row_for_take mem sClk idx0 (if now > s.clock then now else s.clock) = ok (b_exp, s')) ∧
            (s.owed_len.val = (lw.view s.owed).length ∨
              ∃ idx0 b_exp, idx0.val < rs.length ∧
                Tcp.tick_row_for_take mem sClk idx0 (if now > s.clock then now else s.clock) =
                  ok (b_exp, s') ∧
                ∃ idx, (if b_exp then
                  ∃ src dst : U16, seg.header.srcPort = UInt16.ofNat src.val ∧
                    seg.header.dstPort = UInt16.ofNat dst.val ∧
                    Tcp.find_for mem s' network src dst = ok (some idx)
                  else idx = idx0) ∧ Tcp.syn_sent_unsent mem s' idx = ok true)) ∧
          (arrived = .Closed →
            (∀ reply, TcpProtoSpec.ClosedOk arr reply →
              TcpProtoSpec.Lookup.Dispatch (rowsRecords rs) pair arr (.closed reply)) ∨
            (∃ idx0 s1, idx0.val < rs.length ∧
              Tcp.tick_row_for_take mem sClk idx0 (if now > s.clock then now else s.clock) = ok (true, s1))) ∧
          (∀ idx, arrived = .Row idx →
            (idx.val < rs.length ∧ ∃ r, rs[idx.val]? = some (some r) ∧
              ((r.incarnation.state ≠ .Closed ∧ r.incarnation.state ≠ .Listen ∧
                  TcpProtoSpec.Lookup.Dispatch (rowsRecords rs) pair arr (.tcb pair)) ∨
               (r.incarnation.state = .Listen ∧
                  TcpProtoSpec.Lookup.Dispatch (rowsRecords rs) pair arr (.listen (rowAwaits r))))) ∨
            (∃ idx0 s1, idx0.val < rs.length ∧
              Tcp.tick_row_for_take mem sClk idx0 (if now > s.clock then now else s.clock) = ok (true, s1))))) := by
  let sClk : Tcp M Bf Rn Rw Ow := if now > s.clock then { s with clock := now } else s
  have hsClk_rows : sClk.rows = s.rows := by dsimp [sClk]; split <;> rfl
  have hsClk_eta : { sClk with rows := s.rows } = sClk := by rw [← hsClk_rows]
  have hsClk_owed : sClk.owed = s.owed := by dsimp [sClk]; split <;> rfl
  have hsClk_len : sClk.owed_len = s.owed_len := by dsimp [sClk]; split <;> rfl
  have hsc : Tcp.step_clock mem s now = ok (if now > s.clock then now else s.clock, sClk) := by
    unfold Tcp.step_clock; by_cases hgt : now > s.clock <;> simp [sClk, hgt]
  have hcnt1 : mem.fictionet_corelayerRowsSelf_RowsConnInst.count sClk.rows = ok count := by
    rw [hsClk_rows]; exact hcnt
  have hrow1 : ∀ i : Usize, i.val < rs.length →
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row sClk.rows i = ok (rs[i.val]?.join) := by
    rw [hsClk_rows]; exact hrow
  have from_general : Tcp.take_general mem sClk network bytes syns false
      (if now > s.clock then now else s.clock) = ok (arrived, s') → _ :=
    take_fast_from_general lw s s' rs count dgram network bytes syns now arrived hcnt hlen hrow admitted hsyns
  unfold Tcp.take at htake
  rw [hsc, bind_ok] at htake
  dsimp only at htake
  have hite_cases : ∀ {α : Type} {p : Prop} [Decidable p] {a b : Result α} {r : α},
      (if p then a else b) = ok r → (p ∧ a = ok r) ∨ (¬ p ∧ b = ok r) := by
    intro α p _ a b r h
    by_cases hp : p
    · left; exact ⟨hp, by rwa [ite_eq_left_iff.mpr (fun hn => absurd hp hn)] at h⟩
    · right; exact ⟨hp, by rwa [ite_eq_right_iff.mpr (fun hp' => absurd hp' hp)] at h⟩
  rcases hite_cases htake with ⟨hge20, htake⟩ | ⟨-, htake⟩
  swap
  · exact from_general htake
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
  · exact from_general htake
  · obtain ⟨o, ho, htake'⟩ := bind_ok_inv htake; clear htake; rename' htake' => htake
    cases o with
    | none => exact from_general htake
    | some idx =>
      let sp : U16 := UScalar.cast UScalarTy.U16 i2
      let dp : U16 := UScalar.cast UScalarTy.U16 (w0 &&& 65535#u32)
      obtain ⟨ends, hends⟩ : ∃ ends, ends_of network sp dp = ok ends := by
        cases network <;> exact ⟨_, rfl⟩
      rw [find_for_eq_find sClk rs count network sp dp ends hends hcnt1 hlen hrow1] at ho
      have hidx_lt : idx.val < rs.length := by
        obtain ⟨f, hf, hdisp⟩ := TcpLayerDispatch.find_dispatch_rfc sClk rs ends
          { segment := TcpProtoSpec.Segment.mk (TcpProtoSpec.parseHeader ⟪bytes.val⟫) [] [] }
          (by simp [TcpProtoSpec.Lookup.discardsIngress, TcpProtoSpec.discardsBroadcast, TcpProtoSpec.discardsSyn]) count hcnt1 hlen hrow1
        rw [ho] at hf
        obtain rfl := ok_inj hf
        exact hdisp.1
      obtain ⟨back, hrm_eq, hrm_back⟩ := hrm idx hidx_lt
      obtain ⟨⟨o1, back'⟩, hrm', htake'⟩ := bind_ok_inv htake; clear htake; rename' htake' => htake
      rw [hsClk_rows, hrm_eq] at hrm'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hrm')
      cases hrs_idx : rs[idx.val]?.join with
      | none =>
        rw [hrs_idx] at htake hrm_back
        simp only [uncurry_apply_pair] at htake
        rw [hrm_back, ← hsClk_rows] at htake
        exact from_general htake
      | some row =>
        rw [hrs_idx] at htake hrm_back hrm_eq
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
        · rw [hrm_back, hsClk_eta] at htake; exact from_general htake
        have hst_est : row.incarnation.state = .Established := by
          simp only [Bool.and_eq_true] at hfast_cond
          exact hs1_eq.2 hfast_cond.1.1.1.1.1.1.1.2
        have hlen_le_max : bytes.length ≤ row.tx_max_len.val := by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hfast_cond
          simpa [Slice.len_val, TcpLayerArrive.uscalar_le_iff] using hfast_cond.1.1.1.1.1.1.1.1
        obtain ⟨⟨ag, opt_ok, opt_sum, stamps⟩, hopt, htake'⟩ := bind_ok_inv htake; clear htake; rename' htake' => htake
        simp only [uncurry_apply_pair] at htake
        obtain ⟨hag, hopt3_fn⟩ := take_fast_opt_4tuple bytes (UScalar.cast UScalarTy.Usize i4)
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
        · rw [hrm_back, hsClk_eta] at htake; exact from_general htake
        have hopt3 := hopt3_fn hopt_true
        obtain ⟨i19, hi19, htake'⟩ := bind_ok_inv htake; clear htake; rename' htake' => htake
        obtain ⟨i21, hi21, htake'⟩ := bind_ok_inv htake; clear htake; rename' htake' => htake
        obtain ⟨i23, hi23, htake'⟩ := bind_ok_inv htake; clear htake; rename' htake' => htake
        obtain ⟨i25, hi25, htake'⟩ := bind_ok_inv htake; clear htake; rename' htake' => htake
        obtain ⟨i27, hi27, htake'⟩ := bind_ok_inv htake; clear htake; rename' htake' => htake
        obtain ⟨hdr_total, hhdr_tot, htake'⟩ := bind_ok_inv htake; clear htake; rename' htake' => htake
        obtain ⟨text, htext, htake'⟩ := bind_ok_inv htake; clear htake; rename' htake' => htake
        have hrs_some : rs[idx.val]? = some (some row) := by
          cases hq : rs[idx.val]? with
          | none => simp [hq] at hrs_idx
          | some o' =>
            rw [hq] at hrs_idx
            cases o' with
            | none => simp at hrs_idx
            | some r' => simp at hrs_idx; subst hrs_idx; rfl
        have hmem_row : some row ∈ rs := List.mem_of_getElem? hrs_some
        obtain ⟨⟨pc, hpc, htxsum⟩, htxmax⟩ := hcache row hmem_row hst_est
        have hrow_ends : row.incarnation.ends = ends :=
          find_established_ends sClk rs ends count idx row hcnt1 hlen hrow1 ho hrs_some hst_est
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
          take_fast_decode_facts network bytes row.tx_base_sum row.tx_max_len pc w0 seq_wire ack_wire w3 w4
            i2 i4 i5 header_len opt_sum hdr_total stamps h20 hlen_le_max hpc htxmax hw0 hi2 hseqw hackw hw3
            hi4 hi5 hw4 hhlen hhdr_ok htxsum _ hopt3 hhdr_do
        have finish_bad := take_fast_finish_bad network bytes header_len h20 hmax hhl_cases hhl_le_len hdo_eq
        have finish_good := take_fast_finish_good lw s s' rs count dgram network bytes now arrived idx
          sp dp ends header_len os hcnt1 hlen hrow1 hends admitted ho h20 hmax hhl_cases hhl_le_len hsrc hdst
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
          · rw [hrm_back, hsClk_eta] at htake; exact from_general htake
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
            obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj htake)
            have hdec_err := finish_bad sum1 i32 hholds_all hi32 hne0'
            refine Or.inl ⟨.badChecksum, e1.symm, Or.inr ⟨idx, row, back, st', hidx_lt, hrs_some, hrm_eq, ?_⟩,
              decode_err_received _ _ _ hdec_err⟩
            rw [← e2, hr_buf, hs1_eq.1, hf_eq, hi16_eq, hag]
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
              · exact (Prod.mk.inj (ok_inj htake)).1.symm
              · obtain ⟨_, _, htake'⟩ := bind_ok_inv htake; clear htake; rename' htake' => htake
                obtain ⟨⟨_, _⟩, _, htake'⟩ := bind_ok_inv htake; clear htake; rename' htake' => htake
                simp only [uncurry_apply_pair] at htake
                obtain ⟨⟨_, _⟩, _, htake'⟩ := bind_ok_inv htake; clear htake; rename' htake' => htake
                simp only [uncurry_apply_pair] at htake
                rcases hite_cases htake with ⟨-, htake⟩ | ⟨-, htake⟩ <;>
                  exact (Prod.mk.inj (ok_inj htake)).1.symm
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
          · rw [hrm_back, hsClk_eta] at htake; exact from_general htake
          obtain ⟨i29, hi29, htake'⟩ := bind_ok_inv htake; clear htake; rename' htake' => htake
          obtain ⟨i30, hi30, htake'⟩ := bind_ok_inv htake; clear htake; rename' htake' => htake
          have hholds_all : CodecMeaning.Holds i29 (TcpSegmentRfc.pseudoBytes network bytes.length ++ bytes.val) := by
            have := hhdr_holds i29 hi29; rwa [htake_all] at this
          rcases hite_cases htake with ⟨hne0, htake⟩ | ⟨heq0, htake⟩
          · have hne0' : i30 ≠ 0#u16 := by simpa using hne0
            rw [hrm_back, hsClk_eta] at htake
            obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj htake)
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
                exact (Prod.mk.inj (ok_inj htake)).1.symm
            exact finish_good i29 i30 hholds_all hi30 heq0' harr

/-! ## Layer egress pipeline for queued resets (`wake`, `prepare`, `emit`) -/

/-- The `Layer` trait's `wake`, `prepare`, and `emit` on a host with a queued
reset (`owed_len > 0`): `wake` returns `0#u64` (immediate), `prepare` returns a
20-octet TCP datagram header (`protocol = 6#u8`), and `emit` writes a valid
encoded TCP reset satisfying `TcpProtoSpec.RstFormOk` (RFC 9293 §3.5.2). -/
theorem prepare_emit_reset_rfc {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    (lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_OwedSliceOwedInst
      mem.coreconvertAsMutSelf_OwedSliceOwedInst)
    (s : Tcp M Bf Rn Rw Ow) (now : U64) (out : Slice U8)
    (sg : arrive.Seg) (s_in : TcpProtoSpec.Segment) (rep : arrive.Reply)
    (hstart : s.owed_start.val < (lw.view s.owed).length)
    (hlen : s.owed_len.val ≤ (lw.view s.owed).length)
    (hpos : 0 < s.owed_len.val) (hdef : s.deferred_mask = 0#u8) (hout : out.length = 20)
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
      UInt16.ofNat o.ends.remote_port.val = s_in.header.srcPort)
    (howed :
      let o := (lw.view s.owed).val[s.owed_start.val]'hstart
      match rep with
      | .None => False
      | .Reset q => o.seq = q ∧ o.ack = 0#u32 ∧ o.flags = arrive.RST
      | .ResetAck a => o.seq = 0#u32 ∧ o.ack = a ∧ o.flags = (arrive.RST ||| arrive.ACK)) :
    Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake mem s = ok 0#u64 ∧
    ∃ (hdr : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
      (s1 : Tcp M Bf Rn Rw Ow),
      Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem s now =
        ok (some hdr, s1) ∧
      hdr.len = fictionet_proto_tcp.segment.FIXED_LEN ∧
      hdr.requested.protocol = 6#u8 ∧
      hdr.least = 0#usize ∧
      ∃ (s2 : Tcp M Bf Rn Rw Ow) (out' : Slice U8) (r : TcpProtoSpec.Segment),
        Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit mem s1 now out =
          ok (s2, out') ∧
        s2.prepared = .Nothing ∧
        TcpProtoSpec.Encodes net⟦((lw.view s.owed).val[s.owed_start.val]'hstart).ends.network⟧ r
          ⟪out'.val⟫ ∧
        TcpProtoSpec.RstFormOk s_in r := by
  have hpos_u : s.owed_len > 0#usize := hpos
  have hm0 : (0#u8 &&& DEFERRED_OWED) = 0#u8 := by unfold DEFERRED_OWED; decide
  refine ⟨?_, ?_⟩
  · unfold Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake Tcp.earliest
    simp only [hpos_u, hdef, hm0, lift, bind_ok, decide_true, Bool.true_and, ↓reduceIte]
  · obtain ⟨o, ho, hov⟩ := ok_of_spec (Slice.index_usize_spec (lw.view s.owed) s.owed_start hstart)
    obtain ⟨ip, hip⟩ := TcpLayerHost.send_of_owed_ok o fictionet_proto_tcp.segment.FIXED_LEN
    have hproto : ip.protocol = 6#u8 := by
      unfold send_of_owed send_of_with at hip
      obtain ⟨p, hp⟩ := TcpLayerHost.length_ok fictionet_proto_tcp.segment.FIXED_LEN
      cases hn : o.ends.network with
      | V4 _ _ =>
        rw [hn] at hip
        simp only [TcpLayerHost.addresses_of_v4, hp, bind_ok] at hip
        rw [← ok_inj hip]
        simp [PROTOCOL]
      | V6 _ _ =>
        rw [hn] at hip
        simp only [TcpLayerHost.addresses_of_v6, hp, bind_ok] at hip
        rw [← ok_inj hip]
        simp [PROTOCOL]
    have hots : o.ts_present = false := by rw [hov]; exact hts
    by_cases hgt : now > s.clock
    · let s1 : Tcp M Bf Rn Rw Ow := { s with prepared := .Reset, clock := now }
      have hnot : ¬ (now > now) := fun h => Nat.lt_irrefl _ h
      have hclen : Tcp.choose_len mem s now =
          ok (some fictionet_proto_tcp.segment.FIXED_LEN, s1) := by
        unfold Tcp.choose_len Tcp.step_clock
        simp only [hpos_u, hdef, hgt, hm0, lw.as_ref, ho, hots, lift, bind_ok, decide_true,
          Bool.true_or, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, uncurry_apply_pair, s1]
      have hprep : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem s now =
          ok (some { len := fictionet_proto_tcp.segment.FIXED_LEN, requested := ip, least := 0#usize }, s1) := by
        unfold Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
        rw [hclen, bind_ok]
        simp [s1, lw.as_ref, ho, hip]
      obtain ⟨s2, out', r, hwr, henc, hrst_ok⟩ := TcpLayerDispatch.write_reset_rfc lw s1 out sg s_in rep
        hstart hlen hpos hout hts hseq hack hf ht hlt hrst hrep hports howed
      have hemit : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit mem s1 now out =
          ok ({ s2 with prepared := .Nothing }, out') := by
        unfold Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit Tcp.write_chosen
          Tcp.step_clock
        simp [s1, hnot, hwr]
      exact ⟨_, s1, hprep, rfl, hproto, rfl, { s2 with prepared := .Nothing }, out', r, hemit, rfl,
        henc, hrst_ok⟩
    · let s1 : Tcp M Bf Rn Rw Ow := { s with prepared := .Reset }
      have hclen : Tcp.choose_len mem s now =
          ok (some fictionet_proto_tcp.segment.FIXED_LEN, s1) := by
        unfold Tcp.choose_len Tcp.step_clock
        simp only [hpos_u, hdef, hgt, hm0, lw.as_ref, ho, hots, lift, bind_ok, decide_true,
          Bool.true_or, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, uncurry_apply_pair, s1]
      have hprep : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem s now =
          ok (some { len := fictionet_proto_tcp.segment.FIXED_LEN, requested := ip, least := 0#usize }, s1) := by
        unfold Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
        rw [hclen, bind_ok]
        simp [s1, lw.as_ref, ho, hip]
      obtain ⟨s2, out', r, hwr, henc, hrst_ok⟩ := TcpLayerDispatch.write_reset_rfc lw s1 out sg s_in rep
        hstart hlen hpos hout hts hseq hack hf ht hlt hrst hrep hports howed
      have hemit : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit mem s1 now out =
          ok ({ s2 with prepared := .Nothing }, out') := by
        unfold Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit Tcp.write_chosen
          Tcp.step_clock
        simp [s1, hgt, hwr]
      exact ⟨_, s1, hprep, rfl, hproto, rfl, { s2 with prepared := .Nothing }, out', r, hemit, rfl,
        henc, hrst_ok⟩

#print axioms call_rfc
#print axioms connect_rfc
#print axioms listen_call_rfc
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

namespace TcpLayerTopDataGeneralRxBridge

open TcpProtoSpec

/-- The Rust segment `sg` and the decoded segment `s` agree. -/
structure SegRel (sg : arrive.Seg) (s : Segment) : Prop where
  flags : s.header.flags = Flags.ofNat sg.flags.val
  seq : s.header.seq = UInt32.ofNat sg.seq.val
  ack : s.header.ack = UInt32.ofNat sg.ack.val
  window : s.header.window = UInt16.ofNat sg.window.val
  text : sg.text.val = s.data.length
  stamps : sg.stamps.map (fun p => (UInt32.ofNat p.1.val, UInt32.ofNat p.2.val)) = s.tsValues.head?
  text_le : sg.text.val ≤ 65535

end TcpLayerTopDataGeneralRxBridge
