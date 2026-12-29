import FictionetLayerTcp
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Effect.Tcp.TakeGeneral
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Close.Arrive.Common.OwedRepliesHeadSynAckOfIssNone
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Close.Arrive.Untaken.TakeWithCeRoute
import TcpLayer.Lemmas.Data.General.Defs
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveReadyOfTakeWithCe
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Effect.Tcp.TransportNetwork
import TcpLayer.Effect.Tcp.TakeWithMtu
import TcpLayer.Lemmas.Handshake.Cookie.Stash.Inv
import TcpLayer.Lemmas.Handshake.Cookie.Stash.Keep
import TcpLayer.Lemmas.Handshake.Cookie.TakeCookieAck
import TcpLayer.Lemmas.Handshake.Cookie.Stash.Unstash
import TcpLayer.Lemmas.Close.Arrive.Common.RunMtuFree
import TcpLayer.Lemmas.Close.Arrive.Common.FlagsOctet
import TcpLayer.Lemmas.Close.Arrive.Untaken.TakeWithCePhase3ToGeneralReceived
import TcpSegmentRfc.Constants

/-! # A phase-3 arrival's public take, up to flows (`phase3_public_take_flows`)

The phase-3 arrival (`CLOSING`, `LAST-ACK`, `TIME-WAIT`, or an open data state
with FIN) on a host with the carried relation: the arrival (`Takes::arrive`,
`take_with_mtu` at the device MTU) answers what `take_general_with_mtu` at the
device MTU answers on the host with its rows observed, up to the flow table and
the row table's representation. At MTU 0, and for a segment without SYN that
confirms no cookie, it is `take_with_ce`, whose general path reads no MTU
(`run_mtu_free`); on a pure ACK to a `CLOSING` or `LAST-ACK` row with no timer
due, `take` runs `take_predicted_state_ack` and files the row
(`take_with_ce_route`). A SYN at a nonzero MTU takes the general path at the
device MTU on the host itself: the row's timer may be due, the tick may close
it, and the SYN may then reach a listener that seats it at the device MSS
(tests/suite/due_close_syn_device_mtu.rs). An ACK without SYN and RST on a host
that sent a cookie SYN,ACK is, marked CE, the general path at the device MTU
and, unmarked, `take` with the device MTU in the stash (`run_unstash`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopCloseArriveUntaken (SameRows)
open TcpLayerStepClock (effNow)
open TcpLayerTopRowsInvPlus
open TcpLayerTopCloseArriveCommon
open TcpLayerTopDataGeneralDefs (TcpObsEq)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopCloseArriveDuePlus

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

theorem phase3_public_take_flows
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (now : U64) (b : Bl)
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (rowsPlus : RowsInvPlus mem laws config key cookieKey deviceMtu s cs l)
    (notBefore : NotBeforeInv deviceMtu mem laws s cs l)
    (dueBefore : DueInv deviceMtu mem laws s cs l)
    (target : TargetsRow mem s b i row hasFin)
    (unicast : DestinationUnicast b) :
    ∃ net bytes sy ce rows,
      let start : Tcp M Bf Rn Rw Ow := { s with rows := rows }
      TcpTopRel mem laws config key cookieKey deviceMtu start l h ∧
      RowsInvPlus mem laws config key cookieKey deviceMtu start cs l ∧
      NotBeforeInv deviceMtu mem laws start cs l ∧
      DueInv deviceMtu mem laws start cs l ∧ SameRows mem rows s.rows ∧
      (∃ proto dg src dst decoded,
        b = .Upward (.Transport proto dg) ∧
        fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) ∧
        network_of src dst = ok (some net) ∧
        fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes ∧
        fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) ∧
        syns_of dg = ok sy ∧ syn_ignored decoded.fields.flags sy net = ok false ∧
        Tcp.find_for mem start net decoded.fields.source_port decoded.fields.destination_port =
          ok (some i) ∧ SlotSome mem start i row ∧ TcpEffect.dgCe dg = ce) ∧
      TargetsRow mem start b i row hasFin ∧
      ∀ r after, Tcp.take_general_with_mtu mem start net bytes sy ce now deviceMtu = ok (r, after) →
        ∃ sf, Tcp.arrive_ready mem s now b = ok (.Done, sf) ∧
          TcpObsEq mem { sf with flows := after.flows } after := by
  obtain ⟨proto, dg, src, dst, net, bytes, decoded, sy, input, addresses, network, datagram,
    decode, syns, keep, find, slot, fin⟩ := target
  obtain ⟨ce, readCe⟩ : ∃ ce, TcpEffect.dgCe dg = ce := ⟨_, rfl⟩
  have uni := unicast _ _ _ _ _ input addresses network
  have devEq : s.device_mtu = deviceMtu := rel.clock_inv.device_mtu_eq
  have ackZero : s.cookie_ack_mtu = 0#u32 := rel.clock_inv.cookie_ack_mtu_zero
  -- Every route ends here: rows that read as `s`'s, and a native run from each general run.
  have pack : ∀ rows, SameRows mem rows s.rows →
      (∀ r after, Tcp.take_general_with_mtu mem { s with rows := rows } net bytes sy ce now
          deviceMtu = ok (r, after) →
        ∃ sf, Tcp.take_with_mtu mem s net bytes sy ce now s.device_mtu = ok (r, sf) ∧
          TcpObsEq mem { sf with flows := after.flows } after) →
      ∃ net bytes sy ce rows,
        let start : Tcp M Bf Rn Rw Ow := { s with rows := rows }
        TcpTopRel mem laws config key cookieKey deviceMtu start l h ∧
        RowsInvPlus mem laws config key cookieKey deviceMtu start cs l ∧
        NotBeforeInv deviceMtu mem laws start cs l ∧
        DueInv deviceMtu mem laws start cs l ∧ SameRows mem rows s.rows ∧
        (∃ proto dg src dst decoded,
          b = .Upward (.Transport proto dg) ∧
          fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) ∧
          network_of src dst = ok (some net) ∧
          fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes ∧
          fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) ∧
          syns_of dg = ok sy ∧ syn_ignored decoded.fields.flags sy net = ok false ∧
          Tcp.find_for mem start net decoded.fields.source_port decoded.fields.destination_port =
            ok (some i) ∧ SlotSome mem start i row ∧ TcpEffect.dgCe dg = ce) ∧
        TargetsRow mem start b i row hasFin ∧
        ∀ r after, Tcp.take_general_with_mtu mem start net bytes sy ce now deviceMtu =
            ok (r, after) →
          ∃ sf, Tcp.arrive_ready mem s now b = ok (.Done, sf) ∧
            TcpObsEq mem { sf with flows := after.flows } after := by
    intro rows same run
    let start : Tcp M Bf Rn Rw Ow := { s with rows := rows }
    have hobs : TcpObsEq mem start s := ⟨rfl, same.1, same.2⟩
    obtain ⟨startRel, startRows, startNb, startDue⟩ :=
      TcpLayerTopDataGeneralDefs.tcpTopRel_of_obsEq_with_records hobs rel reads rowsPlus.1
        notBefore dueBefore
    have startRec : RecordsInv deviceMtu laws start cs :=
      recordsInv_of_rows rowsPlus.2 same.1 same.2
    have found : Tcp.find_for mem start net decoded.fields.source_port
        decoded.fields.destination_port = ok (some i) :=
      TcpLayerTopCloseArriveUntaken.find_for_congr_ok mem same net _ _ find
    have startSlot : SlotSome mem start i row := by
      obtain ⟨count, counted, inside, readRow⟩ := slot
      exact ⟨count, same.1.trans counted, inside, (same.2 i).trans readRow⟩
    refine ⟨net, bytes, sy, ce, rows, startRel, ⟨startRows, startRec⟩, startNb, startDue, same,
      ⟨proto, dg, src, dst, decoded, input, addresses, network, datagram, decode, syns,
        keep, found, startSlot, readCe⟩,
      ⟨proto, dg, src, dst, net, bytes, decoded, sy, input, addresses, network, datagram,
        decode, syns, keep, found, startSlot, fin⟩, ?_⟩
    intro r after taken
    obtain ⟨sf, native, obs⟩ := run r after taken
    refine ⟨sf, ?_, obs⟩
    rw [input]
    exact TcpLayerTopCloseArriveUntaken.arrive_ready_of_take_with_mtu mem s sf now proto dg
      addresses network datagram syns readCe native uni
  -- The general path on the clocked host itself.
  have direct (route : Tcp.take_with_mtu mem s net bytes sy ce now s.device_mtu =
        Tcp.take_general_with_mtu mem s net bytes sy ce now deviceMtu) :=
    pack s.rows ⟨rfl, fun _ => rfl⟩ fun r after taken =>
      ⟨after, route.trans taken, TcpObsEq.refl mem after⟩
  have octet := TcpLayerTimeWaitRoute.flags_octet decode
  obtain ⟨h20, _, _, headerSize, _⟩ :=
    TcpLayerTopCloseArriveUntaken.decode_received_ok_hdr_facts decode
  obtain ⟨seg, segRead, _⟩ := TcpLayerTopCloseArriveUntaken.seg_of_spec decoded bytes headerSize
  have segFlags : seg.flags = decoded.fields.flags :=
    (TcpLayerArrive.seg_of_facts decoded (Slice.len bytes) seg segRead).2.2.1
  have segOf : ∀ decoded' sg', fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded') →
      arrive.seg_of decoded' (Slice.len bytes) = ok sg' → sg' = seg := by
    intro decoded' sg' decode' seg'
    rw [decode] at decode'
    injection (Result.ok_injective decode') with same
    subst same
    rw [segRead] at seg'
    exact (Result.ok_injective seg').symm
  have long : fictionet_proto_tcp.segment.FIXED_LEN ≤ Slice.len bytes := by
    have fixed : (fictionet_proto_tcp.segment.FIXED_LEN).val = 20 := by
      simp [fictionet_proto_tcp.segment.FIXED_LEN_eq]
    show (fictionet_proto_tcp.segment.FIXED_LEN).val ≤ (Slice.len bytes).val
    rw [fixed, Slice.len_val]; exact h20
  -- The `take_with_ce` route: the general path at MTU 0 on rows that read as `s`'s.
  have viaCe (route : Tcp.take_with_mtu mem s net bytes sy ce now s.device_mtu =
        Tcp.take_with_ce mem s net bytes sy ce now)
      (toZero : ∀ (x : Tcp M Bf Rn Rw Ow) r after, x.cookie_sent_at = s.cookie_sent_at →
        TcpLayerTakeGeneral.Run mem x net bytes sy ce now deviceMtu r after →
        TcpLayerTakeGeneral.Run mem x net bytes sy ce now 0#u32 r after) :
      ∃ rows, SameRows mem rows s.rows ∧
        ∀ r after, Tcp.take_general_with_mtu mem { s with rows := rows } net bytes sy ce now
            deviceMtu = ok (r, after) →
          ∃ sf, Tcp.take_with_mtu mem s net bytes sy ce now s.device_mtu = ok (r, sf) ∧
            TcpObsEq mem { sf with flows := after.flows } after := by
    obtain ⟨rows, same, fold⟩ :=
      TcpLayerTopCloseArriveUntaken.take_with_ce_route rowsPlus.1 notBefore rel.host_queue net
        bytes sy ce now decoded decode
    refine ⟨rows, same, fun r after taken => ?_⟩
    have zeroRun := toZero { s with rows := rows } r after rfl
      (TcpLayerTakeGeneral.to_run_with_mtu mem taken)
    have run := TcpLayerTakeGeneral.of_run mem zeroRun
    rw [TcpLayerTakeGeneral.take_general_step mem { s with rows := rows } net bytes sy ce now] at run
    obtain ⟨sf, native, obs⟩ := fold r after run
    exact ⟨sf, route.trans native, obs⟩
  have viaCe' := fun route toZero =>
    let ⟨rows, same, run⟩ := viaCe route toZero
    pack rows same run
  by_cases zero : deviceMtu = 0#u32
  · subst zero
    exact viaCe' (by rw [devEq]; exact TcpEffect.Tcp.take_with_mtu_zero mem s net bytes sy ce now)
      (fun _ _ _ _ run => run)
  by_cases synClear : decoded.fields.flags &&& arrive.SYN = 0#u8
  · have noSyn : ∀ decoded' sg', fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded') →
        arrive.seg_of decoded' (Slice.len bytes) = ok sg' → sg'.flags &&& arrive.SYN = 0#u8 := by
      intro decoded' sg' decode' seg'
      rw [segOf decoded' sg' decode' seg', segFlags]; exact synClear
    have mtuFree (sent : TcpLayerTimeWaitRoute.ConfirmsNone s seg) :
        ∀ (x : Tcp M Bf Rn Rw Ow) r after, x.cookie_sent_at = s.cookie_sent_at →
          TcpLayerTakeGeneral.Run mem x net bytes sy ce now deviceMtu r after →
          TcpLayerTakeGeneral.Run mem x net bytes sy ce now 0#u32 r after := by
      intro x r after sentEq run
      refine TcpLayerTimeWaitRoute.run_mtu_free mem noSyn ?_ run
      intro decoded' sg' decode' seg'
      rw [segOf decoded' sg' decode' seg']
      unfold TcpLayerTimeWaitRoute.ConfirmsNone; rw [sentEq]; exact sent
    by_cases cookie : s.cookie_sent_at = none
    · exact viaCe'
        (TcpEffect.Tcp.take_with_mtu_no_cookie mem s net bytes sy ce now _ long octet synClear cookie)
        (mtuFree (.inl cookie))
    have sent : s.cookie_sent_at.isSome := Option.ne_none_iff_isSome.mp cookie
    by_cases ack : (decoded.fields.flags &&& (arrive.ACK ||| arrive.RST)) = arrive.ACK
    swap
    · exact viaCe'
        (TcpEffect.Tcp.take_with_mtu_cookie_not_ack mem s net bytes sy ce now _ long octet synClear ack)
        (mtuFree (.inr fun bits => ack (by
          rw [← segFlags]; exact TcpLayerTimeWaitRoute.ack_only_of_confirmBits bits)))
    cases ce with
    | true =>
      exact direct (by
        rw [devEq]
        exact TcpLayerCookieTakeAck.take_with_mtu_cookie_ack_ce s net bytes sy now deviceMtu zero
          long octet synClear ack sent)
    | false =>
      -- `take` with the device MTU in the stash: the general path at MTU 0 there.
      obtain ⟨rows, same, fold⟩ :=
        TcpLayerTopCloseArriveUntaken.take_with_ce_route
          (TcpLayerCookieStash.rowsInv_stash (m := deviceMtu) rowsPlus.1)
          (TcpLayerCookieStash.notBeforeInv_stash notBefore)
          (TcpLayerCookieStash.hostQueueInv_stash rel.host_queue) net bytes sy false now decoded decode
      refine pack rows same fun r after taken => ?_
      have run0 := TcpLayerTakeGeneral.to_run_with_mtu mem taken
      have keepZero : after.cookie_ack_mtu = 0#u32 :=
        (TcpLayerCookieStash.run_keep mem run0).trans ackZero
      have run := TcpLayerTakeGeneral.of_run mem (TcpLayerCookieStash.run_unstash mem zero noSyn run0)
      rw [TcpLayerTakeGeneral.take_general_step mem
        (TcpLayerCookieStash.stash deviceMtu { s with rows := rows }) net bytes sy false now] at run
      obtain ⟨sf, native, obs⟩ := fold r _ run
      have taken0 : Tcp.take mem (TcpLayerCookieStash.stash deviceMtu s) net bytes sy now =
          ok (r, sf) := by
        simpa only [TcpLayerTakeWithCe.take_with_ce_eq, Bool.false_eq_true, ↓reduceIte] using native
      refine ⟨TcpLayerCookieStash.stash 0#u32 sf, ?_, ?_⟩
      · rw [devEq, TcpLayerCookieTakeAck.take_with_mtu_cookie_ack s net bytes sy now deviceMtu zero
          long octet synClear ack sent]
        rw [show ({ s with cookie_ack_mtu := deviceMtu } : Tcp M Bf Rn Rw Ow) =
          TcpLayerCookieStash.stash deviceMtu s from rfl, taken0, bind_ok]
        rfl
      · have e : TcpObsEq mem (TcpLayerCookieStash.stash 0#u32 { sf with flows := after.flows })
            (TcpLayerCookieStash.stash 0#u32 (TcpLayerCookieStash.stash deviceMtu after)) :=
          ⟨congrArg (TcpLayerCookieStash.stash 0#u32) obs.1, obs.2.1, obs.2.2⟩
        have back : TcpLayerCookieStash.stash 0#u32 (TcpLayerCookieStash.stash deviceMtu after) =
            after := by
          show TcpLayerCookieStash.stash 0#u32 after = after
          rw [← keepZero]
        rw [back] at e
        exact e
  · exact direct (by
      rw [devEq]
      exact TcpEffect.Tcp.take_with_mtu_general mem s net bytes sy ce now deviceMtu zero
        (Or.inr ⟨_, octet, synClear⟩))

#print axioms phase3_public_take_flows

end TcpLayerTopCloseArriveDuePlus
