import TcpLayerDispatch
import TcpLayerUser
import TcpLayerSynSent
import TcpLayerCongestion
import TcpLayerSegmentOut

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
  | user.CallError.InsufficientResources => TcpProtoSpec.CallError.insufficientResources)

local notation "LIVE " tr:max =>
  List.any tr TcpProtoSpec.Entry.openCall = true ∧ TcpProtoSpec.ended (TcpProtoSpec.proj tr) = false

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
     port := UInt16.ofNat (UScalar.val (conn.Ends.local_port (conn.Conn.ends r))),
     remote := none } : TcpProtoSpec.Lookup.Awaits AddressesRoutes.Address)

local notation "rowsRecords " rs:max =>
  ({ tcbs := List.filterMap (fun o => match o with
       | some r => match conn.Conn.state r with
         | conn.State.Closed | conn.State.Listen => none
         | _ => some (endsPair (conn.Conn.ends r))
       | none => none) rs,
     listening := List.filterMap (fun o => match o with
       | some r => match conn.Conn.state r with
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
           TcpProtoSpec.Network.ipv6 (UScalar.bv dst) (UScalar.bv src))) } :
    TcpProtoSpec.Arrival)

/-! ## Host user calls (`Tcp.call`, `Tcp.connect`, `Tcp.listen`) -/

/-- Host-level `Tcp.call` against `rfc/tcp` (`RefusedOk`, `SendAfterCloseOk`,
and RFC 9293 §3.10 / MUST-41 `ConnectionDoesNotExist` on missing or stale
handles). -/
theorem call_rfc {M Bf Rw Ow Msg : Type} {mem : memory.Memory M Bf Rw Ow}
    (s s' : Tcp M Bf Rw Ow) (now : U64) (nm : Name)
    (call : fictionet_interface_streams.Call Unit)
    (ans : fictionet_interface_streams.Called (fictionet_interface_streams.Call Unit) user.CallError)
    (net : TcpProtoSpec.Network) (a : TcpProtoSpec.Agreed)
    (tr : List (TcpProtoSpec.Entry Msg)) (t : Nat)
    (data : TcpProtoSpec.Bytes)
    (o : Option (conn.Conn Bf)) (back : Option (conn.Conn Bf) → Rw)
    (hmut : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows nm.row = ok (o, back))
    (hcall : Tcp.call mem s now nm call = ok (ans, s')) :
    (o = none → ans = .Gone .ConnectionDoesNotExist) ∧
    (∀ r, o = some r → r.generation ≠ nm.generation → ans = .Gone .ConnectionDoesNotExist) ∧
    (∀ r, o = some r → r.generation = nm.generation →
      TcpProtoSpec.RefusedOk net a tr →
      (r.state = .Closed → ¬ (LIVE tr)) →
      (r.state = .Listen → TcpProtoSpec.listening tr = true) →
      (r.state ≠ .Closed → r.state ≠ .Listen → LIVE tr ∧ TcpProtoSpec.listening tr = false) →
      (r.send.fin ≠ .None → List.any tr TcpProtoSpec.Entry.closeCall = true) →
      (r.send.fin ≠ .None → r.state ≠ .Closed ∧ r.state ≠ .Listen) →
      (r.state = .FinWait1 ∨ r.state = .FinWait2 ∨ r.state = .Closing ∨
        r.state = .LastAck ∨ r.state = .TimeWait → r.send.fin ≠ .None) →
      (List.any tr TcpProtoSpec.Entry.closeCall = true → r.send.fin ≠ .None) →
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
  obtain ⟨⟨o', back'⟩, hmut', hcall⟩ := bind_ok_inv hcall
  rw [hmut] at hmut'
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
    have hcalls := TcpLayerUser.calls_rfc r net a tr t prior closedR listenR heldR finR finHeld afterFin data none
    cases call with
    | Send count urg =>
      simp only [lift, bind_ok] at hstep
      obtain ⟨⟨done2, row2⟩, hsw, hstep⟩ := bind_ok_inv hstep
      obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj hstep)
      subst e1 e2
      unfold user.Conn.send_written at hsw
      have hsr_eq : user.Conn.send_refusal { r with now := i, owes := true } = user.Conn.send_refusal r := by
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
              have hfin : r.send.fin = .None := by
                cases hf : r.send.fin <;> simp_all [user.Conn.send_refusal]
              have hst1 : r.state ≠ .Closed := by
                intro hc; unfold user.Conn.send_refusal at hopt; rw [hfin, hc] at hopt; simp at hopt
              have hst2 : r.state ≠ .Listen := by
                intro hl; unfold user.Conn.send_refusal at hopt; rw [hfin, hl] at hopt; simp at hopt
              have hlive := heldR hst1 hst2
              have hncl : ¬ (List.any tr TcpProtoSpec.Entry.closeCall = true) :=
                fun hc => closeR hc hfin
              exact ⟨hlive.1, hncl, hlive.2⟩
            · obtain ⟨_, _, hsw⟩ := bind_ok_inv hsw
              have he' := (Prod.mk.inj (ok_inj hsw)).1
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
        have hcr_eq : user.Conn.close_refusal { r with now := i, owes := true } = user.Conn.close_refusal r := by
          unfold user.Conn.close_refusal; rfl
        rw [hcr_eq] at hcl
        obtain ⟨opt, hopt, hcl⟩ := bind_ok_inv hcl
        cases opt with
        | none =>
          cases hs : r.state <;> simp [hs] at hcl
          all_goals
            first
            | (have he' := hcl.1; rw [hdone] at he'; cases he')
            | (obtain ⟨_, _, hcl⟩ := bind_ok_inv hcl
               have he' := (Prod.mk.inj (ok_inj hcl)).1; rw [hdone] at he'; cases he')
            | (split at hcl <;> (have he' := (Prod.mk.inj (ok_inj hcl)).1; rw [hdone] at he'; cases he'))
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
        have har_eq : user.Conn.abort_refusal { r with now := i, owes := true } = user.Conn.abort_refusal r := by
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
theorem connect_rfc {M Bf Rw Ow Msg : Type} {mem : memory.Memory M Bf Rw Ow}
    (s s' : Tcp M Bf Rw Ow) (at' : Usize) (ends : conn.Ends) (now : U64)
    (res : core.result.Result Name user.CallError)
    (net : TcpProtoSpec.Network) (a : TcpProtoSpec.Agreed)
    (tr : List (TcpProtoSpec.Entry Msg)) (t : Nat)
    (localAddress : Option AddressesRoutes.Address)
    (o : Option (conn.Conn Bf)) (back : Option (conn.Conn Bf) → Rw)
    (hmut : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows at' = ok (o, back))
    (hconn : Tcp.connect mem s at' ends now = ok (res, s'))
    (prior : TcpProtoSpec.RefusedOk net a tr) :
    (o = none →
      res = .Err .InsufficientResources ∧
      (¬ (LIVE tr) →
        TcpProtoSpec.RefusedOk net a
          (tr ++ [TcpProtoSpec.Entry.refused t (TcpProtoSpec.UserCall.openActive localAddress false none)
            .insufficientResources]))) ∧
    (∀ r, o = some r →
      (r.state ≠ .Closed → r.state ≠ .Listen → LIVE tr ∧ TcpProtoSpec.listening tr = false) →
      ends.remote_port ≠ 0#u16 →
      (match ends.network with | .V4 _ d => d ≠ 0#u32 | .V6 _ d => d ≠ 0#u128) →
      net = net⟦ends.network⟧ →
      (∀ e, res = .Err e →
        TcpProtoSpec.RefusedOk net a
          (tr ++ [TcpProtoSpec.Entry.refused t (TcpProtoSpec.UserCall.openActive localAddress false none)
            (RFCERR e)])) ∧
      ((r.state = .Closed ∨ r.state = .Listen) → net.remoteGroup = true →
        res = .Err .InvalidRemote)) := by
  unfold Tcp.connect at hconn
  rw [hmut, bind_ok] at hconn
  refine ⟨?_, ?_⟩
  · intro ho
    rw [ho] at hconn
    refine ⟨(Prod.mk.inj (ok_inj hconn)).1.symm, fun hnl => ?_⟩
    unfold TcpProtoSpec.RefusedOk
    rw [TcpLayerUser.forall_snoc]
    exact ⟨prior, hnl⟩
  · intro r ho heldR hport hrem haddr
    rw [ho] at hconn
    obtain ⟨⟨r1, row1⟩, hoa, hconn⟩ := bind_ok_inv hconn
    have hoa_rfc := TcpLayerUser.open_active_rfc r net a tr t localAddress ends prior heldR hport hrem haddr
    unfold user.Conn.open_active at hoa
    have href_eq : user.Conn.open_active_refusal { r with owes := true } ends =
        user.Conn.open_active_refusal r ends := by
      unfold user.Conn.open_active_refusal; rfl
    rw [href_eq] at hoa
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
          obtain ⟨_, _, hoa⟩ := bind_ok_inv hoa
          obtain ⟨_, _, hoa⟩ := bind_ok_inv hoa
          obtain ⟨_, _, hoa⟩ := bind_ok_inv hoa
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
theorem listen_call_rfc {M Bf Rw Ow Msg : Type} {mem : memory.Memory M Bf Rw Ow}
    (s s' : Tcp M Bf Rw Ow) (at' : Usize) (port : U16) (bound : conn.Bound)
    (res : core.result.Result Name user.CallError)
    (net : TcpProtoSpec.Network) (a : TcpProtoSpec.Agreed)
    (tr : List (TcpProtoSpec.Entry Msg)) (t : Nat)
    (localAddress : Option AddressesRoutes.Address)
    (o : Option (conn.Conn Bf)) (back : Option (conn.Conn Bf) → Rw)
    (hmut : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows at' = ok (o, back))
    (hlis : Tcp.listen mem s at' port bound = ok (res, s'))
    (prior : TcpProtoSpec.RefusedOk net a tr) :
    (o = none →
      res = .Err .InsufficientResources ∧
      (¬ (LIVE tr) →
        TcpProtoSpec.RefusedOk net a
          (tr ++ [TcpProtoSpec.Entry.refused t (TcpProtoSpec.UserCall.openPassive localAddress)
            .insufficientResources]))) ∧
    (∀ r, o = some r →
      (r.state = .Closed → ¬ (LIVE tr)) →
      (r.state = .Listen → TcpProtoSpec.listening tr = true) →
      (r.state ≠ .Closed → r.state ≠ .Listen → LIVE tr ∧ TcpProtoSpec.listening tr = false) →
      (r.send.fin ≠ .None → List.any tr TcpProtoSpec.Entry.closeCall = true) →
      (r.send.fin ≠ .None → r.state ≠ .Closed ∧ r.state ≠ .Listen) →
      (r.state = .FinWait1 ∨ r.state = .FinWait2 ∨ r.state = .Closing ∨
        r.state = .LastAck ∨ r.state = .TimeWait → r.send.fin ≠ .None) →
      ∀ e, res = .Err e →
        TcpProtoSpec.RefusedOk net a
          (tr ++ [TcpProtoSpec.Entry.refused t (TcpProtoSpec.UserCall.openPassive localAddress)
            (RFCERR e)])) := by
  unfold Tcp.listen at hlis
  rw [hmut, bind_ok] at hlis
  dsimp only at hlis
  refine ⟨?_, ?_⟩
  · intro ho
    rw [ho] at hlis
    refine ⟨(Prod.mk.inj (ok_inj hlis)).1.symm, fun hnl => ?_⟩
    unfold TcpProtoSpec.RefusedOk
    rw [TcpLayerUser.forall_snoc]
    exact ⟨prior, hnl⟩
  · intro r ho closedR listenR heldR finR finHeld afterFin e hres
    rw [ho] at hlis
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
        obtain ⟨_, _, hop⟩ := bind_ok_inv hop
        obtain ⟨_, _, hop⟩ := bind_ok_inv hop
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

private theorem syn_ignored_clean (dgram : fictionet_interface_datagrams.Datagram (Slice U8))
    (network : fictionet_proto_tcp.segment.Network) (f : U8) (seg : TcpProtoSpec.Segment)
    (hf : seg.header.flags = TcpProtoSpec.Flags.ofNat f.val) :
    ∃ syns, syns_of dgram = ok syns ∧
      syn_ignored f syns network = ok (TcpProtoSpec.discardsSyn inArrival(dgram, network, seg)) := by
  cases network with
  | V4 ns nd => exact TcpLayerHost.syn_ignored_rfc dgram (.V4 ns nd) f seg hf
  | V6 ns nd => exact TcpLayerHost.syn_ignored_rfc dgram (.V6 ns nd) f seg hf

private theorem take_dispatch_core {M Bf Rw Ow : Type} {mem : memory.Memory M Bf Rw Ow}
    (s s' : Tcp M Bf Rw Ow) (rs : List (Option (conn.Conn Bf))) (count : Usize)
    (dgram : fictionet_interface_datagrams.Datagram (Slice U8))
    (network : fictionet_proto_tcp.segment.Network) (specNet : TcpProtoSpec.Network)
    (bytes : Slice U8) (syns : Syns) (now : U64) (arrived : Arrived)
    (hsn : specNet = net⟦network⟧)
    (hcnt : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows = ok count)
    (hlen : count.val = rs.length)
    (hrow : ∀ i : Usize, i.val < rs.length →
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows i = ok (rs[i.val]?.join))
    (hsyns : syns_of dgram = ok syns)
    (htake : (do
      let r ← fictionet_proto_tcp.segment.decode network bytes
      match r with
      | core.result.Result.Ok decoded =>
        let i1 := Slice.len bytes
        let seg ← arrive.seg_of decoded i1
        let b ← syn_ignored seg.flags syns network
        if b then ok (Arrived.Ignored, s)
        else
          let ends ← ends_of network decoded.fields.source_port decoded.fields.destination_port
          let o ← Tcp.find mem s ends
          match o with
          | none =>
            let r1 ← arrive.reset_for seg
            let self1 ← Tcp.owe mem s ends r1
            ok (Arrived.Closed, self1)
          | some «at» =>
            let (o1, row_mut_back) ←
              mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows «at»
            let (t, reply) ←
              match o1 with
              | none => ok (row_mut_back none, arrive.Reply.None)
              | some row =>
                let (reply1, row1) ←
                  arrive_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
                    mem.coreconvertAsMutSelf_BufferSliceU8Inst row decoded seg bytes ends now
                ok (row_mut_back (some row1), reply1)
            let self1 ← Tcp.owe mem { s with rows := t } ends reply
            ok (Arrived.Row «at», self1)
      | core.result.Result.Err _ => ok (Arrived.Dropped, s)) = ok (arrived, s')) :
    match TcpProtoSpec.decode specNet ⟪bytes.val⟫ with
    | .error e =>
        arrived = .Dropped ∧ s' = s ∧ TcpProtoSpec.Received specNet ⟪bytes.val⟫ (.drop e)
    | .ok seg =>
        let arr := inArrival(dgram, network, seg)
        let pair := inPair(network, seg)
        (TcpProtoSpec.discardsSyn arr = true →
          arrived = .Ignored ∧ s' = s ∧
          TcpProtoSpec.Lookup.Dispatch (rowsRecords rs) pair arr .ignored) ∧
        (TcpProtoSpec.discardsSyn arr = false →
          (arrived = .Closed → ∀ reply, TcpProtoSpec.ClosedOk arr reply →
            TcpProtoSpec.Lookup.Dispatch (rowsRecords rs) pair arr (.closed reply)) ∧
          (∀ idx, arrived = .Row idx →
            idx.val < rs.length ∧ ∃ r, rs[idx.val]? = some (some r) ∧
              ((r.state ≠ .Closed ∧ r.state ≠ .Listen ∧
                  TcpProtoSpec.Lookup.Dispatch (rowsRecords rs) pair arr (.tcb pair)) ∨
               (r.state = .Listen ∧
                  TcpProtoSpec.Lookup.Dispatch (rowsRecords rs) pair arr (.listen (rowAwaits r)))))) := by
  cases network <;>
  (dsimp only at hsn ⊢
   subst hsn
   obtain ⟨r, hdec_r, herr, hok⟩ := decode_rfc_clean _ bytes
   rw [hdec_r, bind_ok] at htake
   cases hspec : TcpProtoSpec.decode _ ⟪bytes.val⟫ with
   | error e =>
     obtain ⟨err, rfl⟩ := herr e hspec
     obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj htake)
     exact ⟨e1.symm, e2.symm, decode_err_received _ ⟪bytes.val⟫ e hspec⟩
   | ok seg =>
     obtain ⟨decoded, rfl, hh⟩ := hok seg hspec
     obtain ⟨sg, hsg, htake⟩ := bind_ok_inv htake
     obtain ⟨-, -, gfl, -, -, -, -, -⟩ := TcpLayerArrive.seg_of_facts decoded (Slice.len bytes) sg hsg
     have hflags : seg.header.flags = TcpProtoSpec.Flags.ofNat sg.flags.val := by
       rw [hh, gfl]
     obtain ⟨syns', hsyns', hign⟩ := syn_ignored_clean dgram _ sg.flags seg hflags
     rw [hsyns] at hsyns'
     obtain rfl := ok_inj hsyns'
     rw [hign, bind_ok] at htake
     dsimp only at htake ⊢
     refine ⟨?_, ?_⟩
     · intro hdisc
       rw [hdisc] at htake
       simp only [↓reduceIte] at htake
       obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj htake)
       exact ⟨e1.symm, e2.symm, hdisc⟩
     · intro hdisc
       rw [hdisc] at htake
       simp only [Bool.false_eq_true, ↓reduceIte] at htake
       obtain ⟨ends, hends, htake⟩ := bind_ok_inv htake
       unfold ends_of at hends
       obtain rfl := ok_inj hends
       obtain ⟨found, hfind, -⟩ := TcpLayerDispatch.find_dispatch_rfc s rs _
         { segment := seg } count hcnt hlen hrow
       rw [hfind, bind_ok] at htake
       cases found with
       | none =>
         obtain ⟨_, _, htake⟩ := bind_ok_inv htake
         obtain ⟨_, _, htake⟩ := bind_ok_inv htake
         obtain ⟨e1, -⟩ := Prod.mk.inj (ok_inj htake)
         rw [hh]
         refine ⟨fun _ reply hcl => ?_, fun idx hrow' => absurd (e1.trans hrow') (by simp)⟩
         obtain ⟨f2, hf2, hdisp⟩ := TcpLayerDispatch.find_dispatch_rfc s rs _ _ count hcnt hlen hrow
         rw [hfind] at hf2
         obtain rfl := ok_inj hf2
         exact hdisp reply hcl
       | some idx0 =>
         obtain ⟨_, _, htake⟩ := bind_ok_inv htake
         obtain ⟨_, _, htake⟩ := bind_ok_inv htake
         obtain ⟨_, _, htake⟩ := bind_ok_inv htake
         obtain ⟨e1, -⟩ := Prod.mk.inj (ok_inj htake)
         rw [hh]
         refine ⟨fun hcl' => absurd (e1.trans hcl') (by simp), fun idx hrow' => ?_⟩
         have eidx : idx0 = idx := by
           have := e1.trans hrow'
           injection this
         subst eidx
         obtain ⟨f2, hf2, hdisp⟩ := TcpLayerDispatch.find_dispatch_rfc s rs _ _ count hcnt hlen hrow
         rw [hfind] at hf2
         obtain rfl := ok_inj hf2
         exact hdisp)

/-- Whole-host `Tcp.take` against `rfc/tcp` (`Received`, `discardsSyn`,
`Lookup.Dispatch`, and `ClosedOk`):
* Full owed queue: returns `Arrived.Untaken` and leaves `s` unchanged.
* Malformed / bad-checksum bytes: returns `Arrived.Dropped`, leaves `s`
  unchanged, and satisfies `TcpProtoSpec.Received ... (.drop e)`.
* Decoded segment discarded by MUST-57 / MUST-63 (`discardsSyn = true`):
  returns `Arrived.Ignored`, leaves `s` unchanged, and meets
  `Lookup.Dispatch ... .ignored`.
* Decoded non-discarded segment:
  - `Arrived.Closed`: no TCB or listener matches, meeting
    `Lookup.Dispatch ... (.closed reply)` for every `ClosedOk` reply.
  - `Arrived.Row idx`: matches either an exact TCB (`Lookup.Dispatch ... (.tcb pair)`)
    or a listener with no matching TCB (`Lookup.Dispatch ... (.listen l)`). -/
theorem take_dispatch_rfc {M Bf Rw Ow : Type} {mem : memory.Memory M Bf Rw Ow}
    (lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_OwedSliceOwedInst
      mem.coreconvertAsMutSelf_OwedSliceOwedInst)
    (s s' : Tcp M Bf Rw Ow) (rs : List (Option (conn.Conn Bf))) (count : Usize)
    (dgram : fictionet_interface_datagrams.Datagram (Slice U8))
    (network : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns) (now : U64)
    (arrived : Arrived)
    (hcnt : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows = ok count)
    (hlen : count.val = rs.length)
    (hrow : ∀ i : Usize, i.val < rs.length →
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows i = ok (rs[i.val]?.join))
    (hsyns : syns_of dgram = ok syns)
    (htake : Tcp.take mem s network bytes syns now = ok (arrived, s')) :
    (s.owed_len.val = (lw.view s.owed).length → arrived = .Untaken ∧ s' = s) ∧
    (s.owed_len.val < (lw.view s.owed).length →
      match TcpProtoSpec.decode net⟦network⟧ ⟪bytes.val⟫ with
      | .error e =>
          arrived = .Dropped ∧ s' = s ∧ TcpProtoSpec.Received net⟦network⟧ ⟪bytes.val⟫ (.drop e)
      | .ok seg =>
          let arr := inArrival(dgram, network, seg)
          let pair := inPair(network, seg)
          (TcpProtoSpec.discardsSyn arr = true →
            arrived = .Ignored ∧ s' = s ∧
            TcpProtoSpec.Lookup.Dispatch (rowsRecords rs) pair arr .ignored) ∧
          (TcpProtoSpec.discardsSyn arr = false →
            (arrived = .Closed → ∀ reply, TcpProtoSpec.ClosedOk arr reply →
              TcpProtoSpec.Lookup.Dispatch (rowsRecords rs) pair arr (.closed reply)) ∧
            (∀ idx, arrived = .Row idx →
              idx.val < rs.length ∧ ∃ r, rs[idx.val]? = some (some r) ∧
                ((r.state ≠ .Closed ∧ r.state ≠ .Listen ∧
                    TcpProtoSpec.Lookup.Dispatch (rowsRecords rs) pair arr (.tcb pair)) ∨
                 (r.state = .Listen ∧
                    TcpProtoSpec.Lookup.Dispatch (rowsRecords rs) pair arr (.listen (rowAwaits r))))))) := by
  unfold Tcp.take at htake
  rw [lw.as_ref, bind_ok] at htake
  refine ⟨?_, ?_⟩
  · intro hfull
    have heq : s.owed_len = Slice.len (lw.view s.owed) :=
      UScalar.eq_of_val_eq (by rw [Slice.len_val]; exact hfull)
    simp only [heq, ↓reduceIte] at htake
    obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj htake)
    exact ⟨e1.symm, e2.symm⟩
  · intro hlt
    have hne : ¬ (s.owed_len = Slice.len (lw.view s.owed)) := by
      intro heq
      have := congrArg UScalar.val heq
      rw [Slice.len_val] at this
      omega
    simp only [hne, ↓reduceIte] at htake
    cases network with
    | V4 ns nd =>
      exact take_dispatch_core s s' rs count dgram (.V4 ns nd) _ bytes syns now arrived
        rfl hcnt hlen hrow hsyns htake
    | V6 ns nd =>
      exact take_dispatch_core s s' rs count dgram (.V6 ns nd) _ bytes syns now arrived
        rfl hcnt hlen hrow hsyns htake

/-! ## Layer egress pipeline for queued resets (`wake`, `prepare`, `emit`) -/

/-- The `Layer` trait's `wake`, `prepare`, and `emit` on a host with a queued
reset (`owed_len > 0`): `wake` returns `0#u64` (immediate), `prepare` returns a
20-octet TCP datagram header (`protocol = 6#u8`), and `emit` writes a valid
encoded TCP reset satisfying `TcpProtoSpec.RstFormOk` (RFC 9293 §3.5.2). -/
theorem prepare_emit_reset_rfc {M Bf Rw Ow : Type} {mem : memory.Memory M Bf Rw Ow}
    (lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_OwedSliceOwedInst
      mem.coreconvertAsMutSelf_OwedSliceOwedInst)
    (s : Tcp M Bf Rw Ow) (now : U64) (out : Slice U8)
    (sg : arrive.Seg) (s_in : TcpProtoSpec.Segment) (rep : arrive.Reply)
    (hstart : s.owed_start.val < (lw.view s.owed).length)
    (hlen : s.owed_len.val ≤ (lw.view s.owed).length)
    (hpos : 0 < s.owed_len.val) (hout : out.length = 20)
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
      (s1 : Tcp M Bf Rw Ow),
      Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem s now =
        ok (some hdr, s1) ∧
      hdr.len = fictionet_proto_tcp.segment.FIXED_LEN ∧
      hdr.requested.protocol = 6#u8 ∧
      hdr.least = 0#usize ∧
      ∃ (s2 : Tcp M Bf Rw Ow) (out' : Slice U8) (r : TcpProtoSpec.Segment),
        Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit mem s1 now out =
          ok (s2, out') ∧
        s2.prepared = .Nothing ∧
        TcpProtoSpec.Encodes net⟦((lw.view s.owed).val[s.owed_start.val]'hstart).ends.network⟧ r
          ⟪out'.val⟫ ∧
        TcpProtoSpec.RstFormOk s_in r := by
  have hpos_u : s.owed_len > 0#usize := hpos
  refine ⟨?_, ?_⟩
  · unfold Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake Tcp.earliest
    simp only [hpos_u, ↓reduceIte]
  · obtain ⟨o, ho, hov⟩ := ok_of_spec (Slice.index_usize_spec (lw.view s.owed) s.owed_start hstart)
    obtain ⟨ip, hip⟩ := TcpLayerHost.send_of_ok o.ends.network fictionet_proto_tcp.segment.FIXED_LEN
    have hproto : ip.protocol = 6#u8 := by
      unfold send_of at hip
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
    let s1 : Tcp M Bf Rw Ow := { s with prepared := .Reset }
    have hprep : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem s now =
        ok (some { len := fictionet_proto_tcp.segment.FIXED_LEN, requested := ip, least := 0#usize }, s1) := by
      unfold Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare Tcp.choose
      simp [s1, hpos_u, lw.as_ref, ho, hip]
    obtain ⟨s2, out', r, hwr, henc, hrst_ok⟩ := TcpLayerDispatch.write_reset_rfc lw s1 out sg s_in rep
      hstart hlen hpos hout hseq hack hf ht hlt hrst hrep hports howed
    have hemit : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit mem s1 now out =
        ok ({ s2 with prepared := .Nothing }, out') := by
      unfold Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit Tcp.write_chosen
      simp [s1, hwr]
    exact ⟨_, s1, hprep, rfl, hproto, rfl, { s2 with prepared := .Nothing }, out', r, hemit, rfl,
      henc, hrst_ok⟩

#print axioms call_rfc
#print axioms connect_rfc
#print axioms listen_call_rfc
#print axioms take_dispatch_rfc
#print axioms prepare_emit_reset_rfc

end TcpLayerCalls
