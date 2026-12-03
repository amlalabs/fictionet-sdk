import TcpLayerTopDataPhaseSelect
import TcpLayerStepClock
import TcpLayerTopHandshakeSynSentDropStep
import TcpLayerTopHandshakeSynSentResetStep
import TcpLayerTopHandshakeSynRecvFrontNow
import TcpLayerTier1
import TcpLayerTopHandshakeListenBackpressure
import TcpLayerTopHandshakeSynSentConnRstRow
import TcpLayerTopHandshakeSynRecvArmRstItem
import TcpLayerSynSent
import TcpLayerTopDataGeneralRx
import TcpLayerTopDataGeneralRxRecv

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveUntaken
open TcpLayerTopDataGeneralRx (rxRcvNxt rxRcvWnd)
open TcpLayerTopHandshakeSynSentDropStep (SynSentDropGuard)
open TcpLayerAcceptable (lift_seq_spec ok_of_spec lifted)
open TcpLayerTopHandshakeArriveDispatch (take_eq_take_general_of_phase1 controlOnly_of_row_would_owe_reset)
open TcpLayerTopHandshakeSpecs (step_noop_event step_noop_event_with)
open TcpLayerTopHandshakeRowSpecs (tcpTopRel_of_rowsEquiv tcpTopRel_of_rowsEquiv_with)
open TcpLayerTopTimersTickFrame (SlotUpdate)
open TcpLayerTopHandshakeSynRecvArmRstItem (rstStamp rstMore tx_tos_rst_spec owedItem_replyRst)
open TcpLayerTopHandshakeSynRecvRstObs (rstHeld rstHeld_ok)

set_option autoImplicit false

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

namespace TcpLayerTopHandshakeSynSentFolded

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

/-- The native reset branch on a SYN-SENT segment with a valid ACK. -/
def SynSentResetGuard {Bf Rn : Type} (row : conn.Conn Bf Rn)
    (flags : U8) (wireAck : U32) : Prop :=
  ((flags &&& arrive.ACK) != 0#u8) = true ∧
  ((flags &&& arrive.RST) != 0#u8) = true ∧
  (∀ ack, seq.lift_seq row.send.una wireAck = ok ack →
    ((ack <= row.send.iss) || (ack > row.send.max)) = false)

/-- The native SYN-SENT response to an invalid ACK in a quiet row. -/
def SynSentReplyResetGuard {Bf Rn : Type} (row : conn.Conn Bf Rn)
    (flags : U8) (wireAck : U32) : Prop :=
  ((flags &&& arrive.ACK) != 0#u8) = true ∧
  ((flags &&& arrive.RST) != 0#u8) = false ∧
  (∀ ack, seq.lift_seq row.send.una wireAck = ok ack →
    ((ack <= row.send.iss) || (ack > row.send.max)) = true)

def SynSentQuietOutcome {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls}
    (laws : TcpStorageLaws mem) (s : Tcp M Bf Rn Rw Ow Ls) (row : conn.Conn Bf Rn)
    (flags : U8) (wireAck : U32) (action : RxAction) : Prop :=
  match action with
  | .dropSilent => SynSentDropGuard row flags wireAck
  | .reset => SynSentResetGuard row flags wireAck
  | .replyRst => SynSentReplyResetGuard row flags wireAck ∧
    s.owed_len.val < ((owedLaw laws).view s.owed).length
  | _ => False

/-- Named: a SYN-SENT row whose SYN was sent has no Timestamps in use (OPEN sets
`agreed.stamps` off; only the SYN,ACK that agrees them takes the row out of SYN-SENT), so its
reset carries TSval 0 (RFC 7323 section 3.2: no Timestamps before both SYNs carry them). -/
def SynSentStampsOff {M Bf Rn Rw Ow Ls : Type} (mem : memory.Memory M Bf Rn Rw Ow Ls)
    (laws : TcpStorageLaws mem) (config : memory.Config) (key : Array U8 32#usize) : Prop :=
  ∀ {base : Tcp M Bf Rn Rw Ow Ls} {l : List (CallsEv Msg)} {h : List LayerEv}
    {cs : Nat → List (Inc Msg)} {at_ : Usize} {row : conn.Conn Bf Rn},
    TcpTopRel mem laws config key base l h →
    HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
    RowsInv mem laws config key base cs l →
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
theorem arrive_synSent_quiet_nonProcess_of_stampsOff {M Bf Rn Rw Ow Ls : Type}
    {mem : memory.Memory M Bf Rn Rw Ow Ls} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow Ls} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {b : Bl} {at_ : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool} {outcome : RxAction}
    (rel : TcpTopRel mem laws config key s l h) (target : TargetsRow mem s b at_ row hasFin)
    (state : row.state = .SynSent)
    (ready : row.send.iss.val < row.send.max.val ∨
      outcome = .replyRst ∨ outcome = .dropSilent)
    (quiet : ¬ (row.timers.wake.val ≤ (tcpHostForm config.receive_bytes key).clock l now ∧
      row.timers.wake < seq.FAR))
    (controls : ∀ {proto dg src dst net bytes decoded},
      b = .Upward (.Transport proto dg) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      SynSentQuietOutcome laws s row decoded.fields.flags decoded.fields.acknowledgment outcome)
    (stampsOff : row.agreed.stamps = .Off) :
    ArriveObl mem laws config key s l h now b := by
  refine TcpLayerTopDataPhaseSelect.arrive_selected_of_general_step_unicast rel target ?_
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
  have guard : SynSentQuietOutcome laws s row sg.flags sg.ack outcome := by
    rw [flags, ackBits]
    exact controls hb addresses netRead datagram decode
  obtain ⟨spec, received, _, _, _, _, _, _, _, _, _, flagSpec, _, specAck, _, sourcePort, destPort⟩ :=
    decode_received_ok_spec_facts decode segment
  have wireAck : spec.header.flags.ack = ((sg.flags &&& arrive.ACK) != 0#u8) := by
    rw [flagSpec]
    exact TcpLayerArrive.ok_inj ((TcpLayerArrive.has_ack sg.flags).symm.trans
      (TcpLayerTopCloseArriveSpec.arrive_has_spec sg.flags arrive.ACK))
  have wireRst : spec.header.flags.rst = ((sg.flags &&& arrive.RST) != 0#u8) := by
    rw [flagSpec]
    exact TcpLayerArrive.ok_inj ((TcpLayerArrive.has_rst sg.flags).symm.trans
      (TcpLayerTopCloseArriveSpec.arrive_has_spec sg.flags arrive.RST))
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
  have cycleValue : seq.CYCLE.val = 4294967296 := by unfold seq.CYCLE; rfl
  rw [cycleValue] at cycle
  have limit : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; rfl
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
  have action : ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto x := by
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
      have echoAccepted := TcpLayerTopHandshakeSynSentRecv.rstEchoAccepted_tcp config.receive_bytes key
        inc.agreed inc.proto x
      unfold ActionOk
      rw [phase, echoAccepted]
      dsimp only [x, Rx.seg, dgArrival]
      obtain ⟨iss, _, next, _⟩ := matched.snd_sync fourTuple sent
      rw [iss, next, maxEq, specAck]
      cases outcome <;> simp only [SynSentQuietOutcome] at guard
      case dropSilent =>
        have drop : SynSentDropGuard row sg.flags sg.ack := guard
        have synFalse (notRst : spec.header.flags.rst = false) : spec.header.flags.syn = false := by
          have nativeNotRst := wireRst.symm.trans notRst
          have noSyn := drop.1.resolve_right (fun rst => by rw [nativeNotRst] at rst; cases rst)
          rw [flagSpec]
          exact TcpLayerArrive.ok_inj ((TcpLayerArrive.has_syn sg.flags).symm.trans (by
            rw [TcpLayerTopCloseArriveSpec.arrive_has_spec, noSyn]))
        by_cases ackEnabled : spec.header.flags.ack = true
        · have check := drop.2 (wireAck.symm.trans ackEnabled) ack lift
          simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, ackEnabled,
            true_and, Option.getD_some, badWire, check, ← wireRst]
          cases rst : spec.header.flags.rst
          · simp [synFalse rst]
          · simp
        · have ackOff := Bool.eq_false_iff.mpr ackEnabled
          cases rst : spec.header.flags.rst
          · simp [ackOff, synFalse rst]
          · simp [ackOff]
      case reset =>
        have reset : SynSentResetGuard row sg.flags sg.ack := guard
        have good := reset.2.2 ack lift
        have ackEnabled := wireAck.trans reset.1
        have rstEnabled := wireRst.trans reset.2.1
        simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, ackEnabled,
          true_and, Option.getD_some, badWire, good, rstEnabled]
      case replyRst =>
        have reply : SynSentReplyResetGuard row sg.flags sg.ack := guard.1
        have bad := reply.2.2 ack lift
        have ackEnabled := wireAck.trans reply.1
        have rstDisabled := wireRst.trans reply.2.1
        simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, ackEnabled,
          true_and, Option.getD_some, badWire, bad, rstDisabled]
    · rcases ready.resolve_left sent with rfl | rfl
      · have reply : SynSentReplyResetGuard row sg.flags sg.ack := guard.1
        have ackEnabled := wireAck.trans reply.1
        have rstDisabled := wireRst.trans reply.2.1
        simp [ActionOk, unsentPhase sent, x, Rx.seg, dgArrival, ackEnabled, rstDisabled]
      · have drop : SynSentDropGuard row sg.flags sg.ack := guard
        have noSyn (noRst : spec.header.flags.rst = false) : spec.header.flags.syn = false := by
          have nativeNotRst := wireRst.symm.trans noRst
          have nativeNoSyn := drop.1.resolve_right (fun rst => by rw [nativeNotRst] at rst; cases rst)
          rw [flagSpec]
          exact TcpLayerArrive.ok_inj ((TcpLayerArrive.has_syn sg.flags).symm.trans (by
            rw [TcpLayerTopCloseArriveSpec.arrive_has_spec, nativeNoSyn]))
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
            rw [invalid, wireRst.symm.trans noRst] at nativeCheck
            cases nativeCheck
          simp [ActionOk, unsentPhase sent, x, Rx.seg, dgArrival, noRst, ackDisabled, noSyn noRst]
  have outside : x.d.inWindow = x.seg.isSyn := rfl
  have challenge : ChallengeArrivalOk (tcpLocalConfigOf config.receive_bytes key) tcpEndpointConfig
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
        x.d.action = .dropSilent else ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto x := by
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
  have clockAtMax : nativeClock.val = max effective.val base.clock.val :=
    nativeTime.trans (Nat.max_comm _ _)
  have callTime : nativeClock.val = t := by
    rw [clockAtMax, baseRel.clock_inv.clock_eq]
    exact clock
  have oldClock : row.now.val ≤ nativeClock.val :=
    (baseRel.clock_inv.row_now_le at_ row slot).trans (by rw [clockAtMax]; exact Nat.le_max_right _ _)
  have quietAtClock : ¬ (row.timers.wake ≤ nativeClock ∧ row.timers.wake < seq.FAR) := by
    rintro ⟨due, finite⟩
    have dueTime : row.timers.wake.val ≤ nativeClock.val := due
    rw [callTime] at dueTime
    exact quiet ⟨dueTime, finite⟩
  have nativeFind : Tcp.find_for mem { base with clock := nativeClock } net decoded.fields.source_port
      decoded.fields.destination_port = ok (some at_) :=
    TcpLayerTopDataTake.find_for_congr mem base _ net _ _ rfl (fun _ => rfl) _ find
  have notTimeWait : row.state ≠ .TimeWait := by
    rw [state]
    intro impossible
    cases impossible
  have far : ¬ (nativeClock = seq.FAR ∧ row.incarnation.tw_at_far = true) := by
    rintro ⟨_, flag⟩
    have twFar : row.incarnation.tw_at_far = false := (notBefore.time_wait_only at_ row slot notTimeWait).2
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
    have drop : SynSentDropGuard row sg.flags sg.ack := guard
    obtain ⟨rowsFinal, take, count, atRow, other⟩ :=
      TcpLayerTopHandshakeSynSentDropStep.take_general_synSent_drop_quiet
        mem laws base net bytes sy ce effective decode segment notIgnored nativeFind slot state
        clockAtMax oldClock quietAtClock far unaLimit drop
    have reports : (row.reports.pending || base.reports_owed) = base.reports_owed := by
      cases pending : base.reports_owed
      · rw [baseRel.host_queue.reports_owed_sound pending at_ row slot]; rfl
      · exact Bool.or_true _
    have advice : (row.retrans.negative_advice_owed || base.advice_owed) = base.advice_owed := by
      cases pending : base.advice_owed
      · rw [baseRel.host_queue.advice_owed_sound pending at_ row slot]; rfl
      · exact Bool.or_true _
    rw [reports, advice] at take
    let afterHost : Tcp M Bf Rn Rw Ow Ls := { base with clock := nativeClock, rows := rowsFinal }
    obtain ⟨related, atTime, onTime⟩ :=
      TcpLayerTopHandshakeSynSentDropStep.synSent_drop_step_rel_of_tcb (s' := afterHost) (n' := nativeClock)
        baseRel reads rows notBefore due slot state list matched openTcb
        (x := x) (m := m) rfl receivedInput echo
        rfl rfl rfl rfl rfl readAction rfl outside
        clock.symm reading ports returnRoute dispatch challenge
        clockAtMax rfl rfl rfl rfl rfl rfl rfl rfl rfl count other atRow (Nat.le_refl _) oldClock
    rw [clock] at atTime onTime
    exact ⟨at_, afterHost, _, take, related, atTime, onTime⟩
  case reset =>
    have sent := ready.resolve_right (by decide)
    have reset : SynSentResetGuard row sg.flags sg.ack := guard
    obtain ⟨after, rows', resetNative, take, count, get, other⟩ :=
      TcpLayerTopHandshakeSynSentDropStep.take_general_synSent_reset_ack
        mem laws base net bytes sy ce effective decode segment notIgnored nativeFind slot state
        clockAtMax oldClock quietAtClock far unaLimit una reset.1 reset.2.1 reset.2.2
    have advice : (row.retrans.negative_advice_owed || base.advice_owed) = base.advice_owed := by
      cases has : base.advice_owed
      · rw [baseRel.host_queue.advice_owed_sound has at_ row slot]
        rfl
      · exact Bool.or_true _
    rw [advice] at take
    let afterHost : Tcp M Bf Rn Rw Ow Ls := { base with clock := nativeClock, rows := rows', reports_owed := true }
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
          (congrArg (fun host : Tcp M Bf Rn Rw Ow Ls => host.owed) eq).trans (by split <;> rfl)
        have lenEq : base.owed_len = s.owed_len :=
          (congrArg (fun host : Tcp M Bf Rn Rw Ow Ls => host.owed_len) eq).trans (by split <;> rfl)
        rw [owedEq, lenEq]
        exact originalRoom
      · have eq := baseObservation.1
        subst base
        exact originalRoom
    have geometry := baseRel.clock_inv
    obtain ⟨after, rowsFinal, ends, present, ecr, tos, item, take, frame, count, atRow, other,
      cap, len, older, queuedItem, endRead, _, tosRead, itemEnds, itemTos, itemHop,
      itemPresent, itemStamp, itemEcho, itemSeq, itemAck, itemFlags⟩ :=
      TcpLayerTopHandshakeSynSentDropStep.take_general_synSent_ack_reply_reset
        mem laws base net bytes sy ce effective decode segment notIgnored nativeFind slot state
        clockAtMax oldClock quietAtClock far unaLimit reply.1 reply.2.1 reply.2.2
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
    have pendingAtUna : row.send.una.val < row.send.max.val →
        outstanding (sndState inc.agreed inc.proto) (UInt32.ofNat row.send.una.val) = true := by
      intro pending
      have sent : row.send.iss.val < row.send.max.val := by omega
      have maxEq : row.send.max.val = row.send.iss.val + 1 := by omega
      obtain ⟨iss, sndUna, sndNext, _⟩ := matched.snd_sync fourTuple sent
      have positive : 0 < ((sndState inc.agreed inc.proto).nxt - (sndState inc.agreed inc.proto).una).toNat := by
        rw [sndNext, sndUna, una, maxEq, UInt32.toNat_sub]
        simp only [TcpLayerArrive.ofNat32, Nat.reducePow]
        omega
      unfold outstanding inRange32
      rw [iss, sndUna]
      have dist : SerialArithmetic.distance SerialArithmetic.tcpBits
          (UInt32.ofNat row.send.una.val).toNat (UInt32.ofNat row.send.una.val).toNat = some 0 := by
        unfold SerialArithmetic.distance SerialArithmetic.Valid SerialArithmetic.modulus SerialArithmetic.tcpBits
        have bound := (UInt32.ofNat row.send.una.val).toNat_lt
        simp; omega
      have presentIss : (some (UInt32.ofNat row.send.iss.val)).isSome = true := rfl
      rw [presentIss, Bool.true_and, dist, Option.any_some, decide_eq_true_eq]
      rwa [← sndUna]
    have timeEq : (tcpHostForm config.receive_bytes key).clock (l ++ prelude) effective = t := clock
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
      rw [← callTime, clockAtMax]
      exact Nat.le_trans before (Nat.le_max_right _ _)
    obtain ⟨-, -, noPending, -⟩ := TcpLayerTopHandshakeConnRstLog.connRst_hostReads_of_tcb
      (stamp := rstStamp present ecr) (hold := hold) (more := rstMore inc x m)
      reads matched.in_names list pairNetwork hostTimes rfl matched.not_ended
      matched.not_awaiting_rst matched.not_pending_abort notLastAck notTw matched.no_abort_call
      matched.no_pending_obl openTcb flightBound matched.path_room
      (by cases net <;> simp [Network.version, LocalConfig.pathVersion, tcpLocalConfigOf, fixedHeaderLen,
        netSwap, TcpSegmentRfc.netOf]) rfl
      challenge receive rfl ackTrue
      (fun _ => TcpLayerTopHandshakeSynSentRecv.tsOkNow_false_of_peerSyn_none _
        (TcpLayerTopHandshakeSynSentDropRow.peerSyn_none_of_synSent state matched))
      notCrossing ports returnRoute dispatch (rstHeld_ok _ _) rfl ip
    have matchedAfter := TcpLayerTopHandshakeSynSentConnRstRow.rowMatchesInc_snoc_synSent_connRst
      (bufLaw laws) (runsLaw laws) (t := t) (row := { row with now := nativeClock }) state
      (TcpLayerTopTimersTickRfc.rmi_now_bump matched oldClock) rfl ackTrue rfl pendingAtUna noPending
    have step := TcpLayerTopHandshakeConnRstStep.connRst_step_rel_of_tcb
      (s' := after) (x := x) (m := m) (stamp := rstStamp present ecr) (hold := hold)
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

theorem arrive_synSent_quiet_of_stampsOff {M Bf Rn Rw Ow Ls : Type}
    {mem : memory.Memory M Bf Rn Rw Ow Ls} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow Ls} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {b : Bl} {at_ : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool} {outcome : RxAction}
    (rel : TcpTopRel mem laws config key s l h) (target : TargetsRow mem s b at_ row hasFin)
    (state : row.state = .SynSent) (sent : row.send.iss.val < row.send.max.val)
    (quiet : ¬ (row.timers.wake.val ≤ (tcpHostForm config.receive_bytes key).clock l now ∧
      row.timers.wake < seq.FAR))
    (controls : ∀ {proto dg src dst net bytes decoded},
      b = .Upward (.Transport proto dg) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      SynSentQuietOutcome laws s row decoded.fields.flags decoded.fields.acknowledgment outcome)
    (stampsOff : row.agreed.stamps = .Off) :
    ArriveObl mem laws config key s l h now b := by
  exact arrive_synSent_quiet_nonProcess_of_stampsOff rel target state (.inl sent) quiet controls stampsOff

/-- The native nonprocessing SYN-SENT branches work on the actual folded
receive base as well as the direct CE route. Its selected row has already
sent its SYN and has no due work at the arrival clock. -/
theorem arrive_synSent_quiet {M Bf Rn Rw Ow Ls : Type}
    {mem : memory.Memory M Bf Rn Rw Ow Ls} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow Ls} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {b : Bl} {at_ : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool} {outcome : RxAction}
    (rel : TcpTopRel mem laws config key s l h) (target : TargetsRow mem s b at_ row hasFin)
    (state : row.state = .SynSent) (sent : row.send.iss.val < row.send.max.val)
    (quiet : ¬ (row.timers.wake.val ≤ (tcpHostForm config.receive_bytes key).clock l now ∧
      row.timers.wake < seq.FAR))
    (controls : ∀ {proto dg src dst net bytes decoded},
      b = .Upward (.Transport proto dg) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      SynSentQuietOutcome laws s row decoded.fields.flags decoded.fields.acknowledgment outcome)
    (stampsOff : SynSentStampsOff mem laws config key) :
    ArriveObl mem laws config key s l h now b :=
  let ⟨_, hR, hRows, _, _⟩ := rel.witness
  let ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hslot, _⟩ := target
  arrive_synSent_quiet_of_stampsOff rel target state sent quiet controls
    (stampsOff rel hR hRows hslot state sent)

/-- True when the quiet SYN-SENT row has a checked native arrival branch. -/
def QuietSynSentNonProcess {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls}
    (laws : TcpStorageLaws mem) (s : Tcp M Bf Rn Rw Ow Ls) (time : Nat) (row : conn.Conn Bf Rn)
    (flags : U8) (wireAck : U32) : Prop :=
  row.send.iss.val < row.send.max.val ∧
  ¬ (row.timers.wake.val ≤ time ∧ row.timers.wake < seq.FAR) ∧
  ∃ action, SynSentQuietOutcome laws s row flags wireAck action

/-- The native quiet SYN-SENT branch that requires a reset slot. -/
def QuietSynSentFullReset {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls}
    (laws : TcpStorageLaws mem) (s : Tcp M Bf Rn Rw Ow Ls)
    (time : Nat) (row : conn.Conn Bf Rn) (flags : U8) (wireAck : U32) : Prop :=
  s.owed_len.val = ((owedLaw laws).view s.owed).length ∧
  row.send.iss.val < row.send.max.val ∧
  ¬ (row.timers.wake.val ≤ time ∧ row.timers.wake < seq.FAR) ∧
  SynSentReplyResetGuard row flags wireAck

/-- Backpressure on an invalid ACK that needs a reset leaves the packet offered
and advances both the host and selected SYN-SENT row clocks. -/
theorem arrive_synSent_full_reset_with {M Bf Rn Rw Ow Ls : Type}
    {mem : memory.Memory M Bf Rn Rw Ow Ls} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow Ls} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded} {sy : Syns}
    {slot : Usize} {row : conn.Conn Bf Rn}
    (rel : TcpTopRel mem laws config key s l h)
    (prepare : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now)
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (datagram : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (unicast : (dg.directed_broadcast || (match dg.link with | .Unicast => false | _ => true) ||
      (TcpLayerTopHandshakeArriveBase.netSwap (TcpLayerTopHandshakeArriveBase.netOf net)).localGroup) = false)
    (syns : syns_of dg = ok sy)
    (admitted : syn_ignored decoded.fields.flags sy net = ok false)
    (find : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (selected : SlotSome mem s slot row) (state : row.state = .SynSent)
    (guard : QuietSynSentFullReset laws s ((tcpHostForm config.receive_bytes key).clock l now)
      row decoded.fields.flags decoded.fields.acknowledgment)
    {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hrows : RowsInv mem laws config key s cs l)
    (hnb : NotBeforeInv mem laws s cs l) (hdue : DueInv mem laws s cs l) :
    TcpLayerTopArriveOver.ArriveOblOver mem config key
      (TcpLayerTopArriveOver.RowBumpAt mem laws config key s cs) s l h
      now (.Upward (.Transport proto dg)) := by
  obtain ⟨full, sent, quiet, ackSet, noRst, badAck⟩ := guard
  obtain ⟨ce, ceRead⟩ := TcpLayerTopHandshakeRowSpecs.ce_of_spec net dg
  obtain ⟨input, below, inputBytes, _⟩ := below_transport_eq h proto dg addresses network datagram
  have finish : ∀ (r : Arrived) (next : Tcp M Bf Rn Rw Ow Ls),
      (if ce then Tcp.take_with_ce mem s net bytes sy true now
        else Tcp.take mem s net bytes sy now) = ok (r, next) →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, next) := by
    intro r after take
    refine takes_arrive_of_take_with_ce mem s after now proto dg (r := r) addresses network datagram
      syns ceRead ?_ unicast
    cases ce <;> simpa only [Tcp.take_with_ce, Bool.false_eq_true, ↓reduceIte] using take
  obtain ⟨segment, received, header, _⟩ :=
    TcpLayerCalls.decode_received_rfc_with_options net bytes (.Ok decoded) decode
  have wire : Received (TcpLayerTopHandshakeArriveBase.netOf net) (tcpOcts bytes.val) (.accept segment) := by
    cases net <;> exact received
  have selectedFields := selected
  obtain ⟨count, countRun, indexBound, rowRun⟩ := selectedFields
  have notEstablished : ∀ i r, Tcp.find_for mem s net decoded.fields.source_port
      decoded.fields.destination_port = ok (some i) → SlotSome mem s i r → r.state ≠ .Established := by
    intro i r found atRow
    obtain rfl := Option.some.inj (TcpLayerArrive.ok_inj (find.symm.trans found))
    obtain ⟨_, _, _, read⟩ := atRow
    obtain rfl := Option.some.inj (TcpLayerArrive.ok_inj (rowRun.symm.trans read))
    simp [state]
  obtain ⟨eff, start, clock, equiv, takeEq⟩ :=
    take_eq_take_general_of_phase1 now net bytes sy ce decoded segment rel notEstablished wire header
  obtain ⟨actual, actualClock, effVal, clockLe, _⟩ := TcpLayerStepClock.step_clock_spec mem s now
  have effEq := (Prod.mk.inj (TcpLayerArrive.ok_inj (actualClock.symm.trans clock))).1
  subst actual
  have equivFields := equiv
  obtain ⟨owed, _, owedLen, _, _, _, _, reports, advice, _, _, startClock, startCount, startRows⟩ :=
    equivFields
  change start.clock = eff at startClock
  have startRead : mem.fictionet_corelayerRowsSelf_RowsConnInst.row start.rows slot = ok (some row) :=
    (startRows slot).trans rowRun
  have startSelected : SlotSome mem start slot row :=
    ⟨count, startCount.trans countRun, indexBound, startRead⟩
  have startFind := TcpLayerTopDataTake.find_for_congr mem s start net _ _ startCount startRows _ find
  obtain ⟨_, backward, read, rowMut⟩ := laws.rows.1 start.rows slot
  rw [startRead] at read
  obtain rfl := TcpLayerArrive.ok_inj read
  let stepped : conn.Conn Bf Rn := { row with now := eff }
  let next : Tcp M Bf Rn Rw Ow Ls := { start with rows := backward (some stepped) }
  obtain ⟨nextCount, nextRows⟩ := laws.rows.2.1 start.rows slot row backward rowMut stepped
  have update : SlotUpdate mem start next slot stepped := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, nextCount, ?_, ?_⟩
    · intro j other
      change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (backward (some stepped)) j = _
      rw [nextRows j, ite_eq_right other]
    · change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (backward (some stepped)) slot = _
      rw [nextRows slot, ite_eq_left rfl]
  have rows := hrows
  have notBefore := hnb
  have wake : ¬ (row.timers.wake ≤ eff ∧ row.timers.wake < seq.FAR) := by
    rintro ⟨due, finite⟩
    have time : eff.val = (tcpHostForm config.receive_bytes key).clock l now := by
      change eff.val = max now.val ((tcpHostForm config.receive_bytes key).latest l)
      rw [effVal, ← rel.clock_inv.clock_eq, Nat.max_comm]
    have dueValue : row.timers.wake.val ≤ eff.val := due
    exact quiet ⟨time ▸ dueValue, finite⟩
  have twFar : row.incarnation.tw_at_far = false :=
    (notBefore.time_wait_only slot row selected (by simp [state])).2
  have rowLe := Nat.le_trans (rel.clock_inv.row_now_le slot row selected) clockLe
  have rowNow : (if eff > row.now then eff else row.now) = eff := by
    split
    · rfl
    · apply UScalar.eq_of_val_eq
      rename_i notGt
      change ¬ row.now.val < eff.val at notGt
      omega
  have reportFlag : (row.reports.pending || start.reports_owed) = start.reports_owed := by
    cases h : start.reports_owed
    · have no := rel.host_queue.reports_owed_sound (reports.symm.trans h) slot row selected
      simp [no]
    · simp
  have adviceFlag : (row.retrans.negative_advice_owed || start.advice_owed) = start.advice_owed := by
    cases h : start.advice_owed
    · have no := rel.host_queue.advice_owed_sound (advice.symm.trans h) slot row selected
      simp [no]
    · simp
  have tick : Tcp.tick_row_for_take mem start slot eff = ok (false, next) := by
    rw [TcpLayerTopHandshakeSynRecvTake.tick_row_for_take_quiet_spec mem start slot eff row backward
      rowMut wake (by rw [twFar]; simp) (by change row.state ≠ .Closed; simp [state])]
    simp only [rowNow, reportFlag, adviceFlag, stepped, next]
  have clockStart : Tcp.step_clock mem start eff = ok (eff, start) := by
    rw [TcpLayerStepClock.step_clock_ite]
    simp [startClock]
  have headerFits : 4 * decoded.fields.data_offset.val ≤ (Slice.len bytes).val := by
    have fits := wire.2.2.2.1
    rw [← wire.2.2.2.2.2.1, header] at fits
    simpa [Slice.len_val, Slice.length, tcpOcts] using fits
  have offsetFits : decoded.fields.data_offset.val ≤ 15 := by
    have offset := congrArg Header.dataOffset (wire.2.2.2.2.2.1.symm.trans header)
    dsimp only [parseHeader, byteAt] at offset
    have byteFits : ((tcpOcts bytes.val).getD 12 0).toNat < 256 := UInt8.toNat_lt _
    omega
  obtain ⟨sg, segRead, _, wireAck, flags, _, _, _, _, _⟩ :=
    TcpLayerTopHandshakeRowSpecs.seg_of_spec decoded (Slice.len bytes) offsetFits headerFits
  have segAdmitted : syn_ignored sg.flags sy net = ok false := by rw [flags]; exact admitted
  have tuple : HasFourTuple row.state := by rw [state]; trivial
  have unaNext := ((rows.slot_wf slot row selected).connected tuple).una_le_next
  have nextMax := ((rows.slot_wf slot row selected).connected tuple).next_le_max
  have maxLimit := ((rows.slot_wf slot row selected).connected tuple).max_lt_limit
  have limit : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; rfl
  have unaLimit : row.send.una.val < 2 ^ 62 := by rw [limit] at maxLimit; omega
  have wouldReset : ∀ (host : Tcp M Bf Rn Rw Ow Ls) (r : conn.Conn Bf Rn),
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row host.rows slot = ok (some r) →
      r.state = .SynSent → r.send = row.send →
      Tcp.row_would_owe_reset mem host slot sg = ok true := by
    intro host r read rstate rsend
    have rUna : r.send.una.val < 2 ^ 62 := by rw [rsend]; exact unaLimit
    obtain ⟨ack, lift, resetEq⟩ :=
      TcpLayerTopHandshakeSynSentTake.row_would_owe_reset_synSent_spec mem host slot r sg read rstate rUna
    rw [wireAck, rsend] at lift
    rw [resetEq, flags, noRst, ackSet, rsend]
    simp only [Bool.false_eq_true, ↓reduceIte, badAck ack lift]
  have originalReset := wouldReset s row rowRun state rfl
  have willReset := wouldReset next stepped update.at_row state rfl
  have control : (tcpHostForm config.receive_bytes key).controlOnly l
      (tcpReading.below (downs h) (.record (.Upward (.Transport proto dg)))) := by
    rw [below]
    exact controlOnly_of_row_would_owe_reset src dst net bytes input decoded segment slot sg rel
      network segRead find originalReset (by
        intro other otherSlot _
        obtain ⟨_, _, _, sameRow⟩ := otherSlot
        obtain rfl := Option.some.inj (TcpLayerArrive.ok_inj (rowRun.symm.trans sameRow))
        exact sent) wire header inputBytes
  have fullNext : next.owed_len = Slice.len ((owedLaw laws).view next.owed) := by
    apply UScalar.eq_of_val_eq
    rw [Slice.len_val, update.owed, update.owed_len, owed, owedLen]
    exact full
  have taken := TcpLayerTier1.take_general_reset_queue_full mem start start next net bytes sy ce
    eff eff slot decoded sg _ clockStart decode segRead segAdmitted startFind tick
    ((owedLaw laws).as_ref next.owed) fullNext true willReset (fun impossible => by cases impossible)
  have arrive := finish .Untaken next (takeEq.trans taken)
  let event : CallsEv Msg := .clockTick ((tcpHostForm config.receive_bytes key).clock l now)
  obtain ⟨clockRel, timing, onTime, reads1, rows1, nb1, due1⟩ := step_noop_event_with
    (xs := [.offered (.Upward (.Transport proto dg))]) now eff event rel effVal
    rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ _ impossible => by simp [event] at impossible)
    (unmatchedIcmpOk_append rel.kept.allowed.2.2.2.2.1 (by simp [event]))
    (by simp [event, CallsEv.below, tookBelow]) (by simp [event, CallsEv.above, tookAbove])
    (by simp [event, CallsEv.up, ups]) (by simp [event, CallsEv.down, downs])
    hreads hrows hnb hdue
  obtain ⟨startRel, startRowsInv, startNb, startDue⟩ :=
    tcpTopRel_of_rowsEquiv_with equiv clockRel rows1 nb1 due1
  obtain ⟨nextRel, nextRowsInv, nextNb, nextDue⟩ :=
    TcpLayerTopHandshakeSynRecvFrontNow.rel_row_now_bump_with startRel reads1 startRowsInv startNb
      startDue startSelected update rfl rfl rowLe (by rw [startClock])
  have owe := prepare (by rw [full]; exact rel.clock_inv.owed_cap_pos)
  exact ⟨.Done, next, arrive, trivial, Or.inr ⟨rfl, owe, control, [event],
    ⟨nextRel, reads1, nextRowsInv, nextNb, nextDue, update.count.trans startCount, slot, row, eff,
      selected, rowLe, fun j other => (update.other j other).trans (startRows j), update.at_row⟩,
    timing, onTime⟩⟩


theorem arrive_synSent_full_reset {M Bf Rn Rw Ow Ls : Type}
    {mem : memory.Memory M Bf Rn Rw Ow Ls} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow Ls} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded} {sy : Syns}
    {slot : Usize} {row : conn.Conn Bf Rn}
    (rel : TcpTopRel mem laws config key s l h)
    (prepare : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now)
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (datagram : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (unicast : (dg.directed_broadcast || (match dg.link with | .Unicast => false | _ => true) ||
      (TcpLayerTopHandshakeArriveBase.netSwap (TcpLayerTopHandshakeArriveBase.netOf net)).localGroup) = false)
    (syns : syns_of dg = ok sy)
    (admitted : syn_ignored decoded.fields.flags sy net = ok false)
    (find : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (selected : SlotSome mem s slot row) (state : row.state = .SynSent)
    (guard : QuietSynSentFullReset laws s ((tcpHostForm config.receive_bytes key).clock l now)
      row decoded.fields.flags decoded.fields.acknowledgment) :
    ArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  obtain ⟨cs, hreads, hrows, hnb, hdue⟩ := rel.witness
  exact TcpLayerTopArriveOver.ArriveOblOver.toArriveObl_of_rowBump
    (arrive_synSent_full_reset_with rel prepare addresses network datagram decode unicast syns admitted find selected state guard
      hreads hrows hnb hdue)

#print axioms arrive_synSent_full_reset_with

/-- A quiet SYN-SENT row with a sent SYN can process a peer SYN without RST
when the ACK is absent or the native lifted ACK is acceptable. -/
def SynSentProcessGuard {Bf Rn : Type} (row : conn.Conn Bf Rn)
    (flags : U8) (wireAck : U32) : Prop :=
  ((flags &&& arrive.SYN) != 0#u8) = true ∧
  ((flags &&& arrive.RST) != 0#u8) = false ∧
  (((flags &&& arrive.ACK) != 0#u8) = true →
    ∀ ack, seq.lift_seq row.send.una wireAck = ok ack →
      ((ack <= row.send.iss) || (ack > row.send.max)) = false)

private theorem quiet_synSent_partition {M Bf Rn Rw Ow Ls : Type}
    {mem : memory.Memory M Bf Rn Rw Ow Ls} {laws : TcpStorageLaws mem}
    {s : Tcp M Bf Rn Rw Ow Ls} {row : conn.Conn Bf Rn}
    {time : Nat} {flags : U8} {wireAck : U32}
    (sent : row.send.iss.val < row.send.max.val)
    (quiet : ¬ (row.timers.wake.val ≤ time ∧ row.timers.wake < seq.FAR))
    (unaBound : row.send.una.val < 2 ^ 62)
    (capacity : s.owed_len.val ≤ ((owedLaw laws).view s.owed).length) :
    QuietSynSentNonProcess laws s time row flags wireAck ∨
      QuietSynSentFullReset laws s time row flags wireAck ∨
      SynSentProcessGuard row flags wireAck := by
  have withoutReset (noRst : ((flags &&& arrive.RST) != 0#u8) = false)
      (acceptable : ((flags &&& arrive.ACK) != 0#u8) = true →
        ∀ ack, seq.lift_seq row.send.una wireAck = ok ack →
          ((ack <= row.send.iss) || (ack > row.send.max)) = false) :
      QuietSynSentNonProcess laws s time row flags wireAck ∨
        QuietSynSentFullReset laws s time row flags wireAck ∨
        SynSentProcessGuard row flags wireAck := by
    by_cases syn : ((flags &&& arrive.SYN) != 0#u8) = true
    · exact Or.inr (Or.inr ⟨syn, noRst, acceptable⟩)
    · refine Or.inl ⟨sent, quiet, .dropSilent, Or.inl (Bool.eq_false_iff.mpr syn), ?_⟩
      intro ackFlag ack lift
      exact (acceptable ackFlag ack lift).trans noRst.symm
  by_cases ackSet : ((flags &&& arrive.ACK) != 0#u8) = true
  · obtain ⟨ack, lifted, _⟩ := ok_of_spec (lift_seq_spec row.send.una wireAck unaBound)
    have check : ∀ picked, seq.lift_seq row.send.una wireAck = ok picked →
        ((picked <= row.send.iss) || (picked > row.send.max)) =
        ((ack <= row.send.iss) || (ack > row.send.max)) := by
      intro picked cameFrom
      obtain rfl := TcpLayerArrive.ok_inj (cameFrom.symm.trans lifted)
      rfl
    by_cases bad : ((ack <= row.send.iss) || (ack > row.send.max)) = true
    · by_cases rstSet : ((flags &&& arrive.RST) != 0#u8) = true
      · exact Or.inl ⟨sent, quiet, .dropSilent, Or.inr rstSet,
          fun _ picked native => (check picked native).trans (bad.trans rstSet.symm)⟩
      · have reply : SynSentReplyResetGuard row flags wireAck :=
          ⟨ackSet, Bool.eq_false_iff.mpr rstSet, fun picked native => (check picked native).trans bad⟩
        by_cases room : s.owed_len.val < ((owedLaw laws).view s.owed).length
        · exact Or.inl ⟨sent, quiet, .replyRst, reply, room⟩
        · have full : s.owed_len.val = ((owedLaw laws).view s.owed).length :=
            Nat.le_antisymm capacity (Nat.le_of_not_gt room)
          exact Or.inr (Or.inl ⟨full, sent, quiet, reply⟩)
    · have acceptable := fun picked native => (check picked native).trans (Bool.eq_false_iff.mpr bad)
      by_cases rstSet : ((flags &&& arrive.RST) != 0#u8) = true
      · exact Or.inl ⟨sent, quiet, .reset, ackSet, rstSet, acceptable⟩
      · exact withoutReset (Bool.eq_false_iff.mpr rstSet) (fun _ => acceptable)
  · by_cases rstSet : ((flags &&& arrive.RST) != 0#u8) = true
    · exact Or.inl ⟨sent, quiet, .dropSilent, Or.inr rstSet,
        fun ackFlag => False.elim (ackSet ackFlag)⟩
    · exact withoutReset (Bool.eq_false_iff.mpr rstSet) (fun ackFlag => False.elim (ackSet ackFlag))

/-- SYN-SENT arrivals with an unsent SYN, due work, or a peer SYN to process. -/
def SynSentRemainder {M Bf Rn Rw Ow Ls : Type} (mem : memory.Memory M Bf Rn Rw Ow Ls)
    (laws : TcpStorageLaws mem) (config : memory.Config) (key : Array U8 32#usize)
    (s : Tcp M Bf Rn Rw Ow Ls) (l : List (CallsEv Msg)) (h : List LayerEv) (now : U64) : Prop :=
  ∀ (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address) (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (decoded : fictionet_proto_tcp.segment.Decoded)
    (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn),
    fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
    network_of src dst = ok (some net) →
    fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
    fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
    (dg.directed_broadcast ||
      (match dg.link with | .Unicast => false | _ => true) || (TcpLayerTopHandshakeArriveBase.netSwap (TcpLayerTopHandshakeArriveBase.netOf net)).localGroup) = false →
    syns_of dg = ok sy →
    syn_ignored decoded.fields.flags sy net = ok false →
    Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some slot) →
    SlotSome mem s slot row → row.state = .SynSent →
    (row.send.max.val ≤ row.send.iss.val ∨
      (row.timers.wake.val ≤ (tcpHostForm config.receive_bytes key).clock l now ∧
        row.timers.wake < seq.FAR) ∨
      SynSentProcessGuard row decoded.fields.flags decoded.fields.acknowledgment) →
    ArriveObl mem laws config key s l h now (.Upward (.Transport proto dg))

/-- Select the checked SYN-SENT nonprocessing branch from the dispatcher inputs and pass the
complement, with the same source equations, to the other SYN-SENT leaves, using a host-local
`stampsOff` proof on the current state `s`. -/
theorem connected_synSent_of_remainder_stamps {M Bf Rn Rw Ow Ls : Type}
    {mem : memory.Memory M Bf Rn Rw Ow Ls} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow Ls} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    (rel : TcpTopRel mem laws config key s l h)
    (prepare : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now)
    (remainder : SynSentRemainder mem laws config key s l h now)
    (stampsOff : ∀ (slot : Usize) (row : conn.Conn Bf Rn),
      SlotSome mem s slot row → row.state = .SynSent → row.send.iss.val < row.send.max.val →
      row.agreed.stamps = .Off) :
    ∀ (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
      (src dst : fictionet_core.addresses.Address) (net : fictionet_proto_tcp.segment.Network)
      (bytes : Slice U8) (decoded : fictionet_proto_tcp.segment.Decoded)
      (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn),
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      (dg.directed_broadcast ||
        (match dg.link with | .Unicast => false | _ => true) || (TcpLayerTopHandshakeArriveBase.netSwap (TcpLayerTopHandshakeArriveBase.netOf net)).localGroup) = false →
      syns_of dg = ok sy →
      syn_ignored decoded.fields.flags sy net = ok false →
      Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some slot) →
      SlotSome mem s slot row → row.state = .SynSent →
      ArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  classical
  intro proto dg src dst net bytes decoded sy slot row addresses network datagram decode unicast
    syns ignore find selected state
  have continueWith := remainder proto dg src dst net bytes decoded sy slot row
    addresses network datagram decode unicast syns ignore find selected state
  by_cases sent : row.send.iss.val < row.send.max.val
  case neg => exact continueWith (Or.inl (Nat.le_of_not_gt sent))
  by_cases due : row.timers.wake.val ≤ (tcpHostForm config.receive_bytes key).clock l now ∧
      row.timers.wake < seq.FAR
  · exact continueWith (Or.inr (Or.inl due))
  obtain ⟨_, _, rows, _, _⟩ := rel.witness
  have tuple : HasFourTuple row.state := by rw [state]; trivial
  have unaNext := ((rows.slot_wf slot row selected).connected tuple).una_le_next
  have nextMax := ((rows.slot_wf slot row selected).connected tuple).next_le_max
  have limitBound := ((rows.slot_wf slot row selected).connected tuple).max_lt_limit
  have limit : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; rfl
  have unaBound : row.send.una.val < 2 ^ 62 := by rw [limit] at limitBound; omega
  rcases quiet_synSent_partition sent due unaBound rel.clock_inv.owed_len_le
      (flags := decoded.fields.flags) (wireAck := decoded.fields.acknowledgment) with quiet | full | process
  · let hasFin := ((decoded.fields.flags.val &&& arrive.FIN.val) != 0)
    have target : TargetsRow mem s (.Upward (.Transport proto dg)) slot row hasFin :=
      ⟨proto, dg, src, dst, net, bytes, decoded, sy, rfl, addresses, network, datagram, decode,
        syns, ignore, find, selected, rfl⟩
    obtain ⟨action, outcome⟩ := quiet.2.2
    refine arrive_synSent_quiet_of_stampsOff (outcome := action) rel target state quiet.1 quiet.2.1 ?_
      (stampsOff slot row selected state quiet.1)
    intro proto' dg' src' dst' net' bytes' decoded' transport addresses' network' datagram' decode'
    have sameDatagram : dg' = dg := by cases transport; rfl
    subst dg'
    rw [addresses] at addresses'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj addresses')
    rw [network] at network'
    obtain rfl := Option.some.inj (TcpLayerArrive.ok_inj network')
    rw [datagram] at datagram'
    obtain rfl := TcpLayerArrive.ok_inj datagram'
    rw [decode] at decode'
    have sameDecode : decoded = decoded' := by
      have equal := TcpLayerArrive.ok_inj decode'
      cases equal
      rfl
    subst decoded'
    exact outcome
  · exact arrive_synSent_full_reset rel prepare addresses network datagram decode unicast syns ignore
      find selected state full
  · exact continueWith (Or.inr (Or.inr process))

/-- Select the checked SYN-SENT nonprocessing branch from the dispatcher inputs and pass the
complement, with the same source equations, to the other SYN-SENT leaves. The conclusion is
`TcpLayerTopHandshakeArrivalRoute.ConnectedHandshakeArrival ... .SynSent`, unfolded. -/
theorem connected_synSent_of_remainder {M Bf Rn Rw Ow Ls : Type}
    {mem : memory.Memory M Bf Rn Rw Ow Ls} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow Ls} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    (rel : TcpTopRel mem laws config key s l h)
    (prepare : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now)
    (remainder : SynSentRemainder mem laws config key s l h now)
    (stampsOff : SynSentStampsOff mem laws config key) :
    ∀ (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
      (src dst : fictionet_core.addresses.Address) (net : fictionet_proto_tcp.segment.Network)
      (bytes : Slice U8) (decoded : fictionet_proto_tcp.segment.Decoded)
      (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn),
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      (dg.directed_broadcast ||
        (match dg.link with | .Unicast => false | _ => true) || (TcpLayerTopHandshakeArriveBase.netSwap (TcpLayerTopHandshakeArriveBase.netOf net)).localGroup) = false →
      syns_of dg = ok sy →
      syn_ignored decoded.fields.flags sy net = ok false →
      Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some slot) →
      SlotSome mem s slot row → row.state = .SynSent →
      ArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)) :=
  connected_synSent_of_remainder_stamps rel prepare remainder
    (fun _ _ hslot hst hsent =>
      let ⟨_, hR, hRows, _, _⟩ := rel.witness
      stampsOff rel hR hRows hslot hst hsent)

#print axioms arrive_synSent_quiet_of_stampsOff
#print axioms arrive_synSent_quiet
#print axioms arrive_synSent_full_reset
#print axioms connected_synSent_of_remainder_stamps
#print axioms connected_synSent_of_remainder

end TcpLayerTopHandshakeSynSentFolded
