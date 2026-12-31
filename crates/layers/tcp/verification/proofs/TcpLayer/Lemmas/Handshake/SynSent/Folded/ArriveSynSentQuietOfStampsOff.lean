import TcpLayer.Lemmas.Handshake.Arrive.Base.CeRoute
import TcpLayer.Lemmas.Close.Abort.Records.PathLimitGe32OfRoom
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Close.Arrive.Common.CannotReopen
import TcpLayer.Lemmas.Close.Arrive.Common.OwedRepliesHeadSynAckOfIssNone
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Close.Arrive.Untaken.TakeWithCePhase3ToGeneralReceived
import TcpLayer.Lemmas.Data.General.Defs
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.General.Rx.Recv
import TcpLayer.Lemmas.Data.PhaseSelect
import TcpLayer.Lemmas.Data.Reclaim.NoPendingSnocNonClosed
import TcpLayer.Lemmas.Data.Take.FindForCongr
import TcpLayer.Lemmas.Frame.RowBoundsOfRowsInv
import TcpLayer.Lemmas.Frame.Trans
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.Conn.Rst.Log
import TcpLayer.Lemmas.Handshake.Conn.Rst.Step.AckDeadlinesSnocRst
import TcpLayer.Lemmas.Handshake.Conn.Rst.Step.ConnRstStepRel
import TcpLayer.Lemmas.Handshake.Host.Specs.CallOpenActiveRefusedListen
import TcpLayer.Lemmas.Handshake.SynRecv.Arm.Rst.Item
import TcpLayer.Lemmas.Handshake.SynRecv.Rst.Obs
import TcpLayer.Lemmas.Handshake.SynRecv.Rst.Rfc.ValidTraceUntimedSnocReplyRst
import TcpLayer.Lemmas.Handshake.SynRecv.Take
import TcpLayer.Lemmas.Handshake.SynSent.ConnRstRow
import TcpLayer.Lemmas.Handshake.SynSent.Drop.Row
import TcpLayer.Lemmas.Handshake.SynSent.Drop.Spec.ReducedThisWindowSnocNp
import TcpLayer.Lemmas.Handshake.SynSent.Drop.Step.PhaseSynSentOfRow
import TcpLayer.Lemmas.Handshake.SynSent.Drop.Step.SynSentDropStepRel
import TcpLayer.Lemmas.Handshake.SynSent.Recv
import TcpLayer.Lemmas.Handshake.SynSent.ResetStep
import TcpLayer.Lemmas.Handshake.SynSent.UnsentEcho
import TcpLayer.Lemmas.Recoverable.Entry
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Rfc.RmiEcnHoldClear
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Frame.V6Device

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveUntaken
open TcpLayerTopDataGeneralRx (rxRcvNxt rxRcvWnd)
open TcpLayerTopHandshakeSynSentDropStep (SynSentDropGuard)
open TcpLayerAcceptable (lift_seq_spec ok_of_spec lifted)
open TcpLayerTopHandshakeArriveDispatch (take_eq_take_general_of_phase1)
open TcpLayerTopHandshakeSpecs (step_noop_event step_noop_event_with)
open TcpLayerTopHandshakeRowSpecs (tcpTopRel_of_rowsEquiv tcpTopRel_of_rowsEquiv_with)
open TcpLayerTopHandshakeSynRecvArmRstItem (rstStamp rstMore tx_tos_rst_spec owedItem_replyRst)
open TcpLayerTopHandshakeSynRecvRstObs (rstHeld rstHeld_ok)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopHandshakeSynSentFolded

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-! # SYN-SENT arrivals that process no SYN (RFC 9293 3.10.7.3)

A SYN-SENT row whose SYN was sent and whose timers are not due at the call's
clock takes a segment that processes no SYN in one of three native ways
(`arrive.Conn.arrive_syn_sent`, first, second and fourth checks):

* dropped (`dropSilent`): no SYN, or an RST that carries no acceptable ACK, or
  an unacceptable ACK carrying RST;
* reset (`reset`): an RST with an acceptable ACK closes the row, reported;
* a reset reply (`replyRst`): an unacceptable ACK without RST is answered
  <SEQ=SEG.ACK><CTL=RST> when the reset ring has room
  (`arrive_synSent_quiet`), and the offer stays blocked when it is full
  (`arrive_synSent_full_reset`).

`quiet_synSent_partition` splits every such segment into those cases or a
peer SYN to process (`SynSentProcessGuard`). `SynSentRemainder` is what is
left of a SYN-SENT arrival: an unsent SYN, due timers, or a SYN to process;
`connected_synSent_of_remainder` gives the whole SYN-SENT arrival from it.
-/

private theorem lt32_iff (a b : UInt32) :
    TcpProtoSpec.lt32 a b = true ↔
      0 < (b.toNat + 4294967296 - a.toNat) % 4294967296 ∧
      (b.toNat + 4294967296 - a.toNat) % 4294967296 < 2147483648 := by
  rw [← TcpProtoSpec.SerialEquivalence.lt32_eq]
  unfold TcpProtoSpec.Before.lt32
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  have hsub : (b - a).toNat = (b.toNat + 4294967296 - a.toNat) % 4294967296 := by
    rw [UInt32.toNat_sub]; omega
  rw [hsub]
  simp only [Bool.and_eq_true, decide_eq_true_eq]

private theorem le32_iff (a b : UInt32) :
    TcpProtoSpec.le32 a b = true ↔
      (b.toNat + 4294967296 - a.toNat) % 4294967296 < 2147483648 := by
  unfold TcpProtoSpec.le32
  rw [Bool.or_eq_true, lt32_iff]
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  have heq : (a == b) = true ↔ a.toNat = b.toNat := by
    simp only [beq_iff_eq, UInt32.toNat_inj]
  rw [heq]
  omega

/-- In SYN-SENT (`SND.UNA = ISS`, `SND.NXT = ISS + 1`), the layer's lifted check
`ack ≤ ISS ∨ ack > ISS + 1` matches `rfc/tcp`'s serial check
`le32 SEG.ACK ISS ∨ lt32 (ISS + 1) SEG.ACK` across all 2^32 wire values. -/
private theorem bad_ack_iff (iss ak : Nat) (hge : 4294967296 ≤ iss) (hak : ak < 4294967296) :
    (lifted iss ak ≤ iss ∨ iss + 1 < lifted iss ak) ↔
      (TcpProtoSpec.le32 (UInt32.ofNat ak) (UInt32.ofNat iss) = true ∨
       TcpProtoSpec.lt32 (UInt32.ofNat (iss + 1)) (UInt32.ofNat ak) = true) := by
  rw [le32_iff, lt32_iff]
  have h1 : (UInt32.ofNat ak).toNat = ak := UInt32.toNat_ofNat_of_lt' (by simpa using hak)
  have h2 : (UInt32.ofNat iss).toNat = iss % 4294967296 := by simp
  have h3 : (UInt32.ofNat (iss + 1)).toNat = (iss + 1) % 4294967296 := by simp
  rw [h1, h2, h3]
  unfold lifted TcpLayerAcceptable.dist
  split <;> omega

/-- Decoded segment timestamps in the wire tuple form read by `arrive.seg_of`. -/
abbrev decodedStamps (d : fictionet_proto_tcp.segment.Decoded) : Option (U32 × U32) :=
  d.options.timestamps.map fun ts => (ts.value, ts.echo)

/-- The native reset branch on a SYN-SENT segment with a valid ACK. -/
def SynSentResetGuard {Bf Rn : Type} (row : conn.Conn Bf Rn) (time : Nat)
    (flags : U8) (wireAck : U32) (stamps : Option (U32 × U32)) : Prop :=
  ((flags &&& arrive.ACK) != 0#u8) = true ∧
  ((flags &&& arrive.RST) != 0#u8) = true ∧
  (∀ ack, seq.lift_seq row.send.una wireAck = ok ack →
    (((ack <= row.send.iss) || (ack > row.send.max)) ||
      TcpEffect.echoesUnsentAt row time stamps) = false)

/-- The native SYN-SENT response to an invalid ACK in a quiet row. -/
def SynSentReplyResetGuard {Bf Rn : Type} (row : conn.Conn Bf Rn) (time : Nat)
    (flags : U8) (wireAck : U32) (stamps : Option (U32 × U32)) : Prop :=
  ((flags &&& arrive.ACK) != 0#u8) = true ∧
  ((flags &&& arrive.RST) != 0#u8) = false ∧
  (∀ ack, seq.lift_seq row.send.una wireAck = ok ack →
    (((ack <= row.send.iss) || (ack > row.send.max)) ||
      TcpEffect.echoesUnsentAt row time stamps) = true)

variable {M Bf Rn Rw Ow : Type}

def SynSentQuietOutcome {mem : memory.Memory M Bf Rn Rw Ow}
    (laws : TcpStorageLaws mem) (s : Tcp M Bf Rn Rw Ow) (time : Nat) (row : conn.Conn Bf Rn)
    (flags : U8) (wireAck : U32) (stamps : Option (U32 × U32)) (action : RxAction) : Prop :=
  match action with
  | .dropSilent => SynSentDropGuard row time flags wireAck stamps
  | .reset => SynSentResetGuard row time flags wireAck stamps
  | .replyRst => SynSentReplyResetGuard row time flags wireAck stamps ∧
    s.owed_len.val < ((owedLaw laws).view s.owed).length
  | _ => False

/-- Named: a SYN-SENT row whose SYN was sent has no Timestamps in use (OPEN sets
`agreed.stamps` off; only the SYN,ACK that agrees them takes the row out of SYN-SENT), so its
reset carries TSval 0 (RFC 7323 section 3.2: no Timestamps before both SYNs carry them). -/
def SynSentStampsOff (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (config : TcpHostConfig) (key : Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32) : Prop :=
  ∀ {base : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {cs : Nat → List (Inc Msg)} {at_ : Usize} {row : conn.Conn Bf Rn},
    TcpTopRel mem laws config key cookieKey deviceMtu base l h →
    HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey) →
    RowsInv mem laws config key cookieKey deviceMtu base cs l →
    SlotSome mem base at_ row → row.state = .SynSent → row.send.iss.val < row.send.max.val →
    row.agreed.stamps = .Off

private theorem lastCall_append_singleton {Message α : Type}
    (init : List (Entry Message)) (e : Entry Message) (f : UserCall → Option α) :
    lastCall (init ++ [e]) f =
      match e with
      | .user _ c =>
        match f c with
        | some v => some v
        | none => lastCall init f
      | _ => lastCall init f := by
  unfold lastCall
  rw [List.reverse_append, List.reverse_singleton, List.singleton_append]
  cases e with
  | user t c =>
    simp only [List.filterMap_cons]
    cases f c <;> rfl
  | _ => rfl

theorem activeOpen_of_openCall_not_listens {Message : Type}
    {tr : List (Entry Message)}
    (hopen : tr.any Entry.openCall = true)
    (hnotPass : (lastCall tr (fun c => match c with
      | .openPassive _ => some true
      | .openActive .. => some false
      | _ => none) == some true) = false) :
    (lastCall tr (fun c => match c with
      | .openActive .. => some true
      | .openPassive _ => some false
      | _ => none) == some true) = true := by
  let fP : UserCall → Option Bool := fun c => match c with
    | .openPassive _ => some true
    | .openActive .. => some false
    | _ => none
  let fA : UserCall → Option Bool := fun c => match c with
    | .openActive .. => some true
    | .openPassive _ => some false
    | _ => none
  have hdual : ∀ xs : List (Entry Message),
      xs.any Entry.openCall = true →
      (lastCall xs fP = some true ∧ lastCall xs fA = some false) ∨
      (lastCall xs fP = some false ∧ lastCall xs fA = some true) := by
    intro xs
    induction xs using List.reverseRecOn with
    | nil => intro h; cases h
    | append_singleton init e ih =>
      intro h
      rw [lastCall_append_singleton, lastCall_append_singleton]
      cases e with
      | user t c =>
        cases c with
        | openActive local_ b route =>
          exact Or.inr ⟨rfl, rfl⟩
        | openPassive b =>
          exact Or.inl ⟨rfl, rfl⟩
        | _ =>
          simp only [List.any_append, List.any_cons, List.any_nil, Bool.or_false,
            Entry.openCall] at h
          exact ih h
      | _ =>
        simp only [List.any_append, List.any_cons, List.any_nil, Bool.or_false,
          Entry.openCall] at h
        exact ih h
  rcases hdual tr hopen with ⟨hP, _⟩ | ⟨_, hA⟩
  · exfalso
    have : (lastCall tr fP == some true) = true := by rw [hP]; rfl
    rw [this] at hnotPass
    cases hnotPass
  · change (lastCall tr fA == some true) = true
    rw [hA]
    rfl

/-- The native nonprocessing SYN-SENT branches work on the actual folded
receive base as well as the direct CE route, given `row.agreed.stamps = .Off` directly. -/
theorem arrive_synSent_quiet_nonProcess_of_stampsOff
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {b : Bl} {at_ : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool} {outcome : RxAction}
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h) (target : TargetsRow mem s b at_ row hasFin)
    (state : row.state = .SynSent)
    (ready : row.send.iss.val < row.send.max.val ∨
      outcome = .replyRst ∨ outcome = .dropSilent)
    (quiet : ¬ (row.timers.wake.val ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now ∧
      row.timers.wake < seq.FAR))
    (controls : ∀ {proto dg src dst net bytes decoded},
      b = .Upward (.Transport proto dg) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      SynSentQuietOutcome laws s ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) row
        decoded.fields.flags decoded.fields.acknowledgment (decodedStamps decoded) outcome)
    (stampsOff : row.agreed.stamps = .Off) :
    ArriveObl mem laws config key cookieKey deviceMtu s l h now b := by
  refine TcpLayerTopDataPhaseSelect.arrive_selected_of_general_step_unicast rel target ?_ (TcpLayerArriveSynMtu.ceRoute_of_row rel target
      (fun e => nomatch state.symm.trans e) (fun e => nomatch state.symm.trans e)
      (fun e => nomatch state.symm.trans e) quiet
      (by unfold ClosingTimerInactive; rw [state]; simp))
  intro proto dg src dst net bytes sy ce base effective r t prelude hb addresses netRead datagram
    unicast synsRead _ baseObservation baseRel clock selected
  obtain ⟨p, packet, source, destination, selectedNet, selectedBytes, decoded, selectedSyns,
    input, addr, network, data, decode, syns, ignore, find, slot, _⟩ := selected
  have sameDatagram : packet = dg := by
    have equal := input.symm.trans hb
    cases equal
    rfl
  subst packet
  rw [addresses] at addr
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj addr)
  rw [netRead] at network
  obtain rfl := Option.some.inj (TcpLayerArrive.ok_inj network)
  rw [datagram] at data
  obtain rfl := TcpLayerArrive.ok_inj data
  rw [synsRead] at syns
  obtain rfl := TcpLayerArrive.ok_inj syns
  have fourTuple : HasFourTuple row.state := by rw [state]; trivial
  obtain ⟨cs, reads, rows, notBefore, due⟩ := baseRel.witness
  obtain ⟨inc, last, matched, _⟩ :=
    TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc rows slot fourTuple
  obtain ⟨init, list⟩ := List.getLast?_eq_some_iff.mp last
  obtain ⟨_, _, _, dataFits, _⟩ := TcpLayerTopDataTake.decode_received_ok_bounds net bytes decoded decode
  obtain ⟨sg, segment, _, ackBits, flags, _, _, _, _, _⟩ :=
    TcpLayerTopCloseArriveUntaken.seg_of_spec decoded bytes dataFits
  have notIgnored : syn_ignored sg.flags sy net = ok false := by rw [flags]; exact ignore
  obtain ⟨spec, received, _, optionsRep, _, _, _, _, _, _, stampsEq, flagSpec, _, specAck, _, sourcePort, destPort⟩ :=
    decode_received_ok_spec_facts decode segment
  have guard : SynSentQuietOutcome laws s t row sg.flags sg.ack sg.stamps outcome := by
    rw [flags, ackBits, stampsEq]
    exact controls hb addresses netRead datagram decode
  have wireAck : spec.header.flags.ack = ((sg.flags &&& arrive.ACK) != 0#u8) := by
    rw [flagSpec]
    exact TcpLayerArrive.ok_inj ((TcpLayerArrive.has_ack sg.flags).symm.trans
      (TcpLayerHas.has_eq sg.flags arrive.ACK))
  have wireRst : spec.header.flags.rst = ((sg.flags &&& arrive.RST) != 0#u8) := by
    rw [flagSpec]
    exact TcpLayerArrive.ok_inj ((TcpLayerArrive.has_rst sg.flags).symm.trans
      (TcpLayerHas.has_eq sg.flags arrive.RST))
  obtain ⟨destEq, sourceEq, networkMatch⟩ :=
    find_for_conn_ends mem base net _ _ at_ row find slot fourTuple
  have reverseNetwork : NetMatches net row.ends.network := by
    cases first : net <;> cases second : row.ends.network <;>
      rw [first, second] at networkMatch <;> unfold NetMatches at networkMatch ⊢ <;>
      first | exact False.elim networkMatch | exact ⟨networkMatch.2.symm, networkMatch.1.symm⟩
  obtain ⟨_, _, _, addrRead, matchedNet, _, _, families⟩ := dg_addresses_ok dg
  rw [addresses] at addrRead
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj addrRead)
  rw [netRead] at matchedNet
  obtain rfl := Option.some.inj (TcpLayerArrive.ok_inj matchedNet)
  have source : (TcpSegmentRfc.netOf net).localAddress = toAddr src := by
    rcases families with ⟨a, b, rfl, rfl, rfl⟩ | ⟨a, b, rfl, rfl, rfl⟩ <;> rfl
  obtain ⟨remoteAddr, localAddr, pairNetwork⟩ :=
    pair_addrs_and_network_of_match families reverseNetwork
  have pair := matched.pair_eq fourTuple
  rw [pair] at remoteAddr localAddr pairNetwork
  let x : Rx :=
    { t := t
      bytes := tcpOcts bytes.val
      arrival := dgArrival dg net spec
      d :=
        { rcvNxt := rxRcvNxt row
          rcvWnd := rxRcvWnd row
          inWindow := spec.isSyn
          tsVal := none
          invalidate := false
          verdict := .outsideWindow
          action := outcome
          ceHonored := false
          queued := ((receiveState inc.agreed inc.proto).map (·.queued)).getD []
          rstEcho := if spec.header.flags.rst then (spec.tsValues.map (·.2)).head? else none } }
  let m : RecvMore := { localAddress := toAddr dst, ipOptions := [] }
  have reading : tcpReading.below (downs h) (.record b) =
      .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (x.input m)) := by
    rw [hb, remoteAddr, localAddr]
    refine (below_transport_exact h proto dg addresses netRead datagram).trans ?_
    simp only [Rx.input, x, m, dgArrival, source]
  have ports : x.seg.header.dstPort = inc.pair.localSocket.port ∧
      x.seg.header.srcPort = inc.pair.remoteSocket.port ∧ m.localAddress = inc.pair.localSocket.address := by
    refine ⟨?_, ?_, localAddr.symm⟩
    · show spec.header.dstPort = inc.pair.localSocket.port
      rw [← pair, destPort, ← destEq]
      cases row.ends.network <;> rfl
    · show spec.header.srcPort = inc.pair.remoteSocket.port
      rw [← pair, sourcePort, ← sourceEq]
      cases row.ends.network <;> rfl
  obtain ⟨noIgnore, localAdmitted⟩ := syn_ignored_false_facts synsRead notIgnored flagSpec
  have heldPair := (TcpLayerTopHandshakeArriveDispatch.mem_held_tcbs_iff reads rows inc.pair).mpr
    ⟨at_, row, slot, fourTuple, pair⟩
  have dispatch : Lookup.Dispatch (held cs (toHostLog (l ++ prelude))) inc.pair x.arrival (.tcb inc.pair) :=
    ⟨by
      unfold Lookup.discardsIngress discardsBroadcast
      refine Bool.or_eq_false_iff.mpr ⟨?_, noIgnore⟩
      show (dgArrival dg net spec).broadcastDestination = false
      unfold dgArrival
      cases net <;> exact unicast, rfl, heldPair⟩
  have bound := (rows.slot_wf at_ row slot).connected fourTuple
  have cycle := bound.iss_min
  have issUna := bound.iss_le_una
  have unaNext := bound.una_le_next
  have nextMax := bound.next_le_max
  have maxLimit := bound.max_lt_limit
  have flight := bound.send_room
  have cycleValue : seq.CYCLE.val = 4294967296 := seq.CYCLE_val
  rw [cycleValue] at cycle
  have limit : seq.LIMIT.val = 2 ^ 62 := seq.LIMIT_val
  have unaLimit : row.send.una.val < 2 ^ 62 := by rw [limit] at maxLimit; omega
  have una := (rows.syn_una_iss_sync at_ row slot fourTuple).1 (Or.inl state)
  obtain ⟨ack, lift, value⟩ := ok_of_spec (lift_seq_spec row.send.una sg.ack unaLimit)
  rw [una] at value
  have maxBound := ((rows.pre_sync_clean at_ row slot).2.2 state).2.2.1
  have unsentPhase (unsent : ¬ row.send.iss.val < row.send.max.val) :
      phase inc.agreed inc.proto = .start := by
    have hp := matched.phase_eq
    unfold rowPhase at hp
    rw [state] at hp
    simpa only [unsent, ↓reduceIte] using hp
  have action : ActionOk (netSwap (TcpSegmentRfc.netOf net)) (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu key) inc.agreed inc.proto x := by
    by_cases sent : row.send.iss.val < row.send.max.val
    ·
      have maxEq : row.send.max.val = row.send.iss.val + 1 := by omega
      have wireBound : sg.ack.val < 4294967296 := by have bound := sg.ack.hBounds; simpa using bound
      have badWire :
          (le32 (UInt32.ofNat sg.ack.val) (UInt32.ofNat row.send.iss.val) = true ∨
            lt32 (UInt32.ofNat (row.send.iss.val + 1)) (UInt32.ofNat sg.ack.val) = true) ↔
          ((ack <= row.send.iss) || (ack > row.send.max)) = true := by
        rw [← bad_ack_iff _ _ cycle wireBound, ← value, ← maxEq]
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        exact Iff.rfl
      have phase := TcpLayerTopHandshakeSynSentDropStep.phase_synSent_of_row matched state sent
      have echoAccepted := TcpLayerTopHandshakeSynSentRecv.rstEchoAccepted_tcp (deviceMtu := deviceMtu) (config.receive_bytes (slotRecordId at_ row)) key
        inc.agreed inc.proto x
      have echoEq : TcpEffect.echoesUnsentAt row t sg.stamps =
          synSentUnsentEcho (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu key) inc.proto x :=
        TcpLayerTopHandshakeSynSentUnsentEcho.echoesUnsentAt_eq_synSentUnsentEcho (x := x)
          reads rows slot list matched state sent optionsRep.ts segment
      have cfgCheck : (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu key).checkSynSentTsEcho = true := rfl
      unfold ActionOk
      rw [phase, echoAccepted, cfgCheck, ← echoEq]
      dsimp only [x, Rx.seg, dgArrival]
      obtain ⟨iss, _, next, _⟩ := matched.snd_sync fourTuple sent
      rw [iss, next, maxEq, specAck]
      cases outcome <;> simp only [SynSentQuietOutcome] at guard
      case dropSilent =>
        have drop : SynSentDropGuard row t sg.flags sg.ack sg.stamps := guard
        have synFalse (notRst : spec.header.flags.rst = false) : spec.header.flags.syn = false := by
          have nativeNotRst := wireRst.symm.trans notRst
          have noSyn := drop.1.resolve_right (fun rst => by rw [nativeNotRst] at rst; cases rst)
          rw [flagSpec]
          exact TcpLayerArrive.ok_inj ((TcpLayerArrive.has_syn sg.flags).symm.trans (by
            rw [TcpLayerHas.has_eq, noSyn]))
        by_cases ackEnabled : spec.header.flags.ack = true
        · have check := drop.2 (wireAck.symm.trans ackEnabled) ack lift
          rw [← wireRst] at check
          cases rst : spec.header.flags.rst
          · rw [rst] at check
            obtain ⟨goodAck, goodEcho⟩ := Bool.or_eq_false_iff.mp check
            simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, ackEnabled,
              true_and, Option.getD_some, badWire, goodAck, goodEcho, synFalse rst]
          · rw [rst] at check
            rcases Bool.or_eq_true_iff.mp check with badAck | badEcho
            · simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, ackEnabled,
                true_and, Option.getD_some, badWire, badAck]
            · by_cases badAck : ((ack <= row.send.iss) || (ack > row.send.max)) = true
              · simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, ackEnabled,
                  true_and, Option.getD_some, badWire, badAck]
              · have goodAck := Bool.eq_false_iff.mpr badAck
                simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, ackEnabled,
                  true_and, Option.getD_some, badWire, goodAck, badEcho]
        · have ackOff := Bool.eq_false_iff.mpr ackEnabled
          cases rst : spec.header.flags.rst
          · simp [ackOff, synFalse rst]
          · simp [ackOff]
      case reset =>
        have reset : SynSentResetGuard row t sg.flags sg.ack sg.stamps := guard
        have good := reset.2.2 ack lift
        obtain ⟨goodAck, goodEcho⟩ := Bool.or_eq_false_iff.mp good
        have ackEnabled := wireAck.trans reset.1
        have rstEnabled := wireRst.trans reset.2.1
        simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, ackEnabled,
          true_and, Option.getD_some, badWire, goodAck, goodEcho, rstEnabled]
      case replyRst =>
        have reply : SynSentReplyResetGuard row t sg.flags sg.ack sg.stamps := guard.1
        have bad := reply.2.2 ack lift
        have ackEnabled := wireAck.trans reply.1
        have rstDisabled := wireRst.trans reply.2.1
        rcases Bool.or_eq_true_iff.mp bad with badAck | badEcho
        · simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, ackEnabled,
            true_and, Option.getD_some, badWire, badAck, rstDisabled]
        · by_cases badAck : ((ack <= row.send.iss) || (ack > row.send.max)) = true
          · simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, ackEnabled,
              true_and, Option.getD_some, badWire, badAck, rstDisabled]
          · have goodAck := Bool.eq_false_iff.mpr badAck
            simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, ackEnabled,
              true_and, Option.getD_some, badWire, goodAck, badEcho, rstDisabled]
    · rcases ready.resolve_left sent with rfl | rfl
      · have reply : SynSentReplyResetGuard row t sg.flags sg.ack sg.stamps := guard.1
        have ackEnabled := wireAck.trans reply.1
        have rstDisabled := wireRst.trans reply.2.1
        simp [ActionOk, unsentPhase sent, x, Rx.seg, dgArrival, ackEnabled, rstDisabled]
      · have drop : SynSentDropGuard row t sg.flags sg.ack sg.stamps := guard
        have noSyn (noRst : spec.header.flags.rst = false) : spec.header.flags.syn = false := by
          have nativeNotRst := wireRst.symm.trans noRst
          have nativeNoSyn := drop.1.resolve_right (fun rst => by rw [nativeNotRst] at rst; cases rst)
          rw [flagSpec]
          exact TcpLayerArrive.ok_inj ((TcpLayerArrive.has_syn sg.flags).symm.trans (by
            rw [TcpLayerHas.has_eq, nativeNoSyn]))
        by_cases rstEnabled : spec.header.flags.rst = true
        · simp [ActionOk, unsentPhase sent, x, Rx.seg, dgArrival, rstEnabled]
        · have noRst := Bool.eq_false_iff.mpr rstEnabled
          have ackDisabled : spec.header.flags.ack = false := by
            apply Bool.eq_false_iff.mpr
            intro ackEnabled
            have nativeCheck := drop.2 (wireAck.symm.trans ackEnabled) ack lift
            have invalid : ((ack <= row.send.iss) || (ack > row.send.max)) = true := by
              apply Bool.or_eq_true_iff.mpr
              by_cases below : ack.val ≤ row.send.iss.val
              · exact Or.inl (decide_eq_true below)
              · exact Or.inr (decide_eq_true (show row.send.max.val < ack.val by omega))
            rw [invalid, Bool.true_or, wireRst.symm.trans noRst] at nativeCheck
            cases nativeCheck
          simp [ActionOk, unsentPhase sent, x, Rx.seg, dgArrival, noRst, ackDisabled, noSyn noRst]
  have outside : x.d.inWindow = x.seg.isSyn := rfl
  have challenge : ChallengeArrivalOk (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu key) tcpEndpointConfig
      inc.agreed (entries inc.log) x := by
    simp [ChallengeArrivalOk, x]
  have echo : if x.seg.header.flags.rst then OptionChoice (x.seg.tsValues.map (·.2)) x.d.rstEcho
      else x.d.rstEcho = none := by
    dsimp only [x, Rx.seg, dgArrival]
    by_cases reset : spec.header.flags.rst = true
    · simpa only [reset, ↓reduceIte] using
        TcpLayerTopDataGeneralRxRecv.optionChoice_head (spec.tsValues.map (·.2))
    · simp only [reset, Bool.false_eq_true, ↓reduceIte]
  have returnRoute : x.arrival.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood := by
    change false = true → _
    intro impossible
    cases impossible
  have receivedInput : ∀ n, HostForm.network inc.pair = some n → Received n x.bytes (.accept x.seg) := by
    intro n same
    rw [pairNetwork] at same
    cases same
    exact received
  have readAction : ∀ n, HostForm.network inc.pair = some n →
      if discardsSyn x.arrival || (x.seg.header.flags.syn && n.localGroup) then
        x.d.action = .dropSilent else ActionOk n (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu key) inc.agreed inc.proto x := by
    intro n found
    rw [pairNetwork] at found
    cases found
    have kept : discardsSyn x.arrival = false := noIgnore
    have unicast : (x.seg.header.flags.syn && (netSwap (TcpSegmentRfc.netOf net)).localGroup) = false :=
      localAdmitted
    simp only [kept, unicast, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    exact action
  obtain ⟨nativeClock, _, nativeTime, _, _⟩ :=
    TcpLayerStepClock.step_clock_spec mem base effective
  have clockAtMax : nativeClock.val = max (callTime effective) base.clock.val :=
    nativeTime.trans (Nat.max_comm _ _)
  have nativeAt : nativeClock.val = t := by
    rw [clockAtMax, baseRel.clock_inv.clock_eq]
    exact clock
  have oldClock : row.now.val ≤ nativeClock.val :=
    (baseRel.clock_inv.row_now_le at_ row slot).trans (by rw [clockAtMax]; exact Nat.le_max_right _ _)
  have quietAtClock : ¬ (row.timers.wake ≤ nativeClock ∧ row.timers.wake < seq.FAR) := by
    rintro ⟨due, finite⟩
    have dueTime : row.timers.wake.val ≤ nativeClock.val := due
    rw [nativeAt] at dueTime
    exact quiet ⟨dueTime, finite⟩
  have nativeFind : Tcp.find_for mem { base with clock := nativeClock } net decoded.fields.source_port
      decoded.fields.destination_port = ok (some at_) :=
    TcpLayerFindFor.find_for_same find rfl
  have notTimeWait : row.state ≠ .TimeWait := by
    rw [state]
    intro impossible
    cases impossible
  have far : ¬ (nativeClock = seq.FAR ∧ row.incarnation.tw_at_far = true) := by
    rintro ⟨_, flag⟩
    have twFar : row.incarnation.tw_at_far = false := (notBefore.time_wait_only at_ row slot
      ⟨notTimeWait, Or.inl (by rw [state]; exact conn.State.noConfusion)⟩).2
    rw [twFar] at flag
    cases flag
  have openTcb : phase inc.agreed inc.proto ≠ .start ∨
      listens inc.log = false ∧ activeOpen inc.log = true := by
    by_cases sent : row.send.iss.val < row.send.max.val
    · left
      rw [TcpLayerTopHandshakeSynSentDropStep.phase_synSent_of_row matched state sent]
      decide
    · right
      have live := matched.live_sync fourTuple
      have opened : (entries inc.log).any Entry.openCall = true := by
        have connected := live.1
        unfold connectionLive at connected
        have hp : phase inc.agreed (proj (entries inc.log)) = .start := unsentPhase sent
        rw [hp] at connected
        simp only [bne_self_eq_false, Bool.and_false, Bool.or_false, Bool.and_eq_true] at connected
        exact connected.1
      exact ⟨live.2 state, activeOpen_of_openCall_not_listens opened (live.2 state)⟩
  cases outcome <;> simp only [SynSentQuietOutcome] at guard
  case dropSilent =>
    have drop : SynSentDropGuard row nativeClock.val sg.flags sg.ack sg.stamps := by
      rw [nativeAt]; exact guard
    obtain ⟨rowsFinal, take, count, atRow, other⟩ :=
      TcpLayerTopHandshakeSynSentDropStep.take_general_synSent_drop_quiet
        mem laws base net bytes sy ce effective decode segment notIgnored nativeFind slot state
        clockAtMax oldClock quietAtClock far unaLimit una drop
    have reports : (row.reports.pending || base.reports_owed) = base.reports_owed := by
      cases pending : base.reports_owed
      · rw [baseRel.host_queue.reports_owed_sound pending at_ row slot]; rfl
      · exact Bool.or_true _
    have advice : (row.retrans.negative_advice_owed || base.advice_owed) = base.advice_owed := by
      cases pending : base.advice_owed
      · rw [baseRel.host_queue.advice_owed_sound pending at_ row slot]; rfl
      · exact Bool.or_true _
    rw [reports, advice] at take
    let afterHost : Tcp M Bf Rn Rw Ow := { base with clock := nativeClock, rows := rowsFinal }
    obtain ⟨related, atTime, onTime⟩ :=
      TcpLayerTopHandshakeSynSentDropStep.synSent_drop_step_rel_of_tcb (s' := afterHost) (n' := nativeClock)
        baseRel reads rows notBefore due slot state list matched openTcb
        (x := x) (m := m) rfl receivedInput echo
        rfl rfl rfl rfl rfl readAction rfl outside
        clock.symm reading ports returnRoute dispatch challenge
        clockAtMax rfl rfl rfl rfl rfl rfl rfl rfl rfl count other atRow rfl oldClock
    rw [clock] at atTime onTime
    exact ⟨at_, afterHost, _, take, related, atTime, onTime⟩
  case reset =>
    have sent := ready.resolve_right (by decide)
    have reset : SynSentResetGuard row t sg.flags sg.ack sg.stamps := guard
    obtain ⟨after, rows', resetNative, take, count, get, other⟩ :=
      TcpLayerTopHandshakeSynSentDropStep.take_general_synSent_reset_ack
        mem laws base net bytes sy ce effective decode segment notIgnored nativeFind slot state
        clockAtMax oldClock quietAtClock far unaLimit una reset.1 reset.2.1
        (fun ack' lift' => by
          change (((ack' <= row.send.iss) || (ack' > row.send.max)) ||
            TcpEffect.echoesUnsentAt row nativeClock.val sg.stamps) = false
          rw [nativeAt]; exact reset.2.2 ack' lift')
    have advice : (row.retrans.negative_advice_owed || base.advice_owed) = base.advice_owed := by
      cases has : base.advice_owed
      · rw [baseRel.host_queue.advice_owed_sound has at_ row slot]
        rfl
      · exact Bool.or_true _
    rw [advice] at take
    let afterHost : Tcp M Bf Rn Rw Ow := { base with clock := nativeClock, rows := rows', reports_owed := true }
    obtain ⟨related, atTime, onTime⟩ :=
      TcpLayerTopHandshakeSynSentResetStep.synSent_reset_step_rel (s' := afterHost)
        baseRel reads rows notBefore due slot state sent list matched resetNative
        (x := x) (m := m) rfl receivedInput echo
        rfl rfl rfl rfl rfl readAction rfl outside
        clock.symm reading ports returnRoute dispatch challenge clockAtMax
        rfl rfl rfl rfl rfl rfl rfl rfl rfl count other get (Nat.le_refl _)
    rw [clock] at related atTime onTime
    exact ⟨at_, afterHost, _, take, related, atTime, onTime⟩

  case replyRst =>
    obtain ⟨reply, originalRoom⟩ := guard
    have room : base.owed_len.val < ((owedLaw laws).view base.owed).length := by
      cases ce
      · have eq := baseObservation.1.1
        have owedEq : base.owed = s.owed :=
          (congrArg (fun host : Tcp M Bf Rn Rw Ow => host.owed) eq).trans (by split <;> rfl)
        have lenEq : base.owed_len = s.owed_len :=
          (congrArg (fun host : Tcp M Bf Rn Rw Ow => host.owed_len) eq).trans (by split <;> rfl)
        rw [owedEq, lenEq]
        exact originalRoom
      · have eq := baseObservation.1
        subst base
        exact originalRoom
    have geometry := baseRel.clock_inv
    obtain ⟨after, rowsFinal, ends, present, ecr, tos, item, take, frame, count, atRow, other,
      cap, len, older, queuedItem, endRead, _, tosRead, itemEnds, itemTos, itemHop,
      itemPresent, itemStamp, itemEcho, itemMss, itemSeq, itemAck, itemFlags⟩ :=
      TcpLayerTopHandshakeSynSentDropStep.take_general_synSent_ack_reply_reset
        mem laws base net bytes sy ce effective decode segment notIgnored nativeFind slot state
        clockAtMax oldClock quietAtClock far unaLimit una reply.1 reply.2.1
        (fun ack' lift' => by
          change (((ack' <= row.send.iss) || (ack' > row.send.max)) ||
            TcpEffect.echoesUnsentAt row nativeClock.val sg.stamps) = true
          rw [nativeAt]; exact reply.2.2 ack' lift')
        geometry.owed_cap_pos geometry.owed_cap_ok geometry.owed_start_lt room
        stampsOff
    have endMatch : ends = row.ends :=
      TcpLayerArrive.ok_inj (endRead.symm.trans (ends_of_eq_row_ends reverseNetwork
        sourceEq.symm destEq.symm))
    have tosMatch : tos = row.tos &&& 252#u8 :=
      TcpLayerArrive.ok_inj (tosRead.symm.trans (tx_tos_rst_spec
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        { row with now := nativeClock, owes := true }))
    let hold := rstHeld inc.agreed (inc.proto ++ [.received x])
    have itemMatches := owedItem_replyRst item x m t present ecr hold matched fourTuple pairNetwork
      (itemEnds.trans endMatch) (itemTos.trans tosMatch) itemHop itemPresent itemStamp itemEcho
      (by change spec.header.ack = UInt32.ofNat item.seq.val; rw [itemSeq, specAck])
      itemAck itemFlags ports.1 ports.2.1
    have noPeer := TcpLayerTopHandshakeSynSentDropRow.peerSyn_none_of_synSent state matched
    have notCrossing :=
      TcpLayerTopHandshakeSynSentDropSpec.crossingSynAck_false_of_peerSyn_none noPeer x
    have receive := TcpLayerTopHandshakeSynSentRecv.recvOk_preSync_np _ _ inc.agreed inc.proto x
      noPeer (by change RxAction.replyRst ≠ .process; decide)
      (receivedInput _ pairNetwork) echo rfl rfl rfl rfl rfl
      (readAction _ pairNetwork) rfl outside
    have ackTrue : x.seg.header.flags.ack = true := wireAck.trans reply.1
    have reports : (row.reports.pending || base.reports_owed) = base.reports_owed := by
      cases pending : base.reports_owed
      · rw [baseRel.host_queue.reports_owed_sound pending at_ row slot]; rfl
      · exact Bool.or_true _
    have advice : (row.retrans.negative_advice_owed || base.advice_owed) = base.advice_owed := by
      cases pending : base.advice_owed
      · rw [baseRel.host_queue.advice_owed_sound pending at_ row slot]; rfl
      · exact Bool.or_true _
    have ip := TcpLayerTopDataReclaim.abortRstMore_ipFields tcpEndpointConfig
      inc.pair.localSocket.address (entries inc.log ++ [.received x m])
    have bounds : TcpLayerTopFrame.RowBounds row :=
      TcpLayerTopFrame.rowBounds_of_rowsInv rows slot fourTuple
    have timeEq : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock (l ++ prelude) effective = t := clock
    have stateFacts := matched.state_sync fourTuple
    have notTw : timeWait inc.agreed inc.proto = false := by rw [stateFacts.1, state]
    have notLastAck : lastAck inc.agreed inc.proto = false := by rw [stateFacts.2.2.1, state]
    have flightBound : (sndState inc.agreed inc.proto).iss.isSome = true →
        ((sndState inc.agreed inc.proto).nxt - (sndState inc.agreed inc.proto).una).toNat ≤
          2147483648 := by
      intro present
      by_cases sent : row.send.iss.val < row.send.max.val
      · have sync := matched.snd_sync fourTuple sent
        rw [sync.2.1, sync.2.2.1, UInt32.toNat_sub]
        simp only [TcpLayerArrive.ofNat32, Nat.reducePow]
        omega
      · have equal : row.send.max.val = row.send.iss.val := by omega
        have absent := TcpLayerTopTimersTickRow.sndState_iss_none_of_ourSyns_nil inc.agreed inc.proto
          (matched.unsent_syn_no_syns fourTuple equal).1
        rw [absent] at present
        cases present
    have hostTimes : ∀ e ∈ toHostLog (l ++ prelude), ∀ te, e.time = some te → te ≤ t := by
      intro e member te recorded
      have before := baseRel.clock_inv.host_time_le e member te recorded
      rw [← nativeAt, clockAtMax]
      exact Nat.le_trans before (Nat.le_max_right _ _)
    obtain ⟨-, -, noPending, -⟩ := TcpLayerTopHandshakeConnRstLog.connRst_hostReads_of_tcb
      (stamp := rstStamp present ecr) (hold := hold) (more := rstMore inc x m)
      reads matched.in_names list pairNetwork hostTimes rfl matched.not_ended
      matched.not_awaiting_rst matched.not_pending_abort notLastAck notTw matched.no_abort_call
      matched.no_pending_obl openTcb flightBound matched.path_room
      (by
        cases net <;> simp only [Network.version, LocalConfig.pathVersion,
          fixedHeaderLen, netSwap, TcpSegmentRfc.netOf]
        · exact TcpLayerTopCloseAbort.tcpDeviceMms_ge_32_of_range .v4
            baseRel.clock_inv.device_mtu_range (fun e => nomatch e)
        · exact TcpLayerTopCloseAbort.tcpDeviceMms_ge_32_of_range .v6
            baseRel.clock_inv.device_mtu_range
            (fun _ => (matched.v6_version fourTuple pairNetwork rfl).imp id
              (fun _ => by omega))) rfl
      challenge receive rfl ackTrue
      (fun _ => TcpLayerTopHandshakeSynSentRecv.tsOkNow_false_of_peerSyn_none _
        (TcpLayerTopHandshakeSynSentDropRow.peerSyn_none_of_synSent state matched))
      notCrossing ports returnRoute dispatch (rstHeld_ok _ _) rfl ip rows.handOffs_complete
    have matchedAfter := TcpLayerTopHandshakeSynSentConnRstRow.rowMatchesInc_snoc_synSent_connRst
      (bufLaw laws) (runsLaw laws) (t := t) (row := { row with now := nativeClock }) state
      (TcpLayerTopTimersTickRfc.rmi_now_bump matched oldClock) rfl ackTrue rfl bounds noPending
    have step := TcpLayerTopHandshakeConnRstStep.connRst_step_rel_of_tcb
      (s' := after) (x := x) (m := m) (stamp := rstStamp present ecr) (hold := hold)
      (hs'_gen := by rw [frame]) (hs'_ck := by rw [frame]) (hs'_am := by rw [frame]) (hs'_dev := by rw [frame])
      (more := rstMore inc x m) (item := item) (ow := true)
      baseRel reads rows notBefore due slot (Or.inl state) list matched openTcb pairNetwork
      rfl ackTrue
      (fun _ => TcpLayerTopHandshakeSynSentRecv.tsOkNow_false_of_peerSyn_none _
        (TcpLayerTopHandshakeSynSentDropRow.peerSyn_none_of_synSent state matched))
      notCrossing clock.symm reading ports returnRoute dispatch challenge receive
      (rstHeld_ok _ _) rfl ip (by rw [frame]; exact clockAtMax) (by rw [frame]) cap len room
      older queuedItem (by rw [timeEq]; exact itemMatches) (by rw [frame]) (by rw [frame])
      (by rw [frame]; exact reports) (by rw [frame]; exact advice) (by rw [frame]) (by rw [frame])
      (by rw [frame]; exact count) (fun j ne => by rw [frame]; exact other j ne)
      nativeClock oldClock (by rw [frame]) (by rw [frame]; exact atRow) (fun _ => rfl)
      (by rw [timeEq]; exact matchedAfter)
    obtain ⟨related, atTime, onTime⟩ := step
    rw [clock] at related atTime onTime
    exact ⟨at_, after, _, take, related, atTime, onTime⟩

theorem arrive_synSent_quiet_of_stampsOff
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {b : Bl} {at_ : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool} {outcome : RxAction}
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h) (target : TargetsRow mem s b at_ row hasFin)
    (state : row.state = .SynSent) (sent : row.send.iss.val < row.send.max.val)
    (quiet : ¬ (row.timers.wake.val ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now ∧
      row.timers.wake < seq.FAR))
    (controls : ∀ {proto dg src dst net bytes decoded},
      b = .Upward (.Transport proto dg) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      SynSentQuietOutcome laws s ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) row
        decoded.fields.flags decoded.fields.acknowledgment (decodedStamps decoded) outcome)
    (stampsOff : row.agreed.stamps = .Off) :
    ArriveObl mem laws config key cookieKey deviceMtu s l h now b := by
  exact arrive_synSent_quiet_nonProcess_of_stampsOff rel target state (.inl sent) quiet controls stampsOff

/-- True when the quiet SYN-SENT row has a checked native arrival branch. -/
def QuietSynSentNonProcess {mem : memory.Memory M Bf Rn Rw Ow}
    (laws : TcpStorageLaws mem) (s : Tcp M Bf Rn Rw Ow) (time : Nat) (row : conn.Conn Bf Rn)
    (flags : U8) (wireAck : U32) (stamps : Option (U32 × U32)) : Prop :=
  row.send.iss.val < row.send.max.val ∧
  ¬ (row.timers.wake.val ≤ time ∧ row.timers.wake < seq.FAR) ∧
  ∃ action, SynSentQuietOutcome laws s time row flags wireAck stamps action

/-- The native quiet SYN-SENT branch that requires a reset slot. -/
def QuietSynSentFullReset {mem : memory.Memory M Bf Rn Rw Ow}
    (laws : TcpStorageLaws mem) (s : Tcp M Bf Rn Rw Ow)
    (time : Nat) (row : conn.Conn Bf Rn) (flags : U8) (wireAck : U32)
    (stamps : Option (U32 × U32)) : Prop :=
  s.owed_len.val = ((owedLaw laws).view s.owed).length ∧
  row.send.iss.val < row.send.max.val ∧
  ¬ (row.timers.wake.val ≤ time ∧ row.timers.wake < seq.FAR) ∧
  SynSentReplyResetGuard row time flags wireAck stamps

/-- A quiet SYN-SENT row with a sent SYN can process a peer SYN without RST
when the ACK is absent or the native lifted ACK is acceptable. -/
def SynSentProcessGuard {Bf Rn : Type} (row : conn.Conn Bf Rn) (time : Nat)
    (flags : U8) (wireAck : U32) (stamps : Option (U32 × U32)) : Prop :=
  ((flags &&& arrive.SYN) != 0#u8) = true ∧
  ((flags &&& arrive.RST) != 0#u8) = false ∧
  (((flags &&& arrive.ACK) != 0#u8) = true →
    ∀ ack, seq.lift_seq row.send.una wireAck = ok ack →
      (((ack <= row.send.iss) || (ack > row.send.max)) ||
        TcpEffect.echoesUnsentAt row time stamps) = false)

#print axioms arrive_synSent_quiet_of_stampsOff
end TcpLayerTopHandshakeSynSentFolded
