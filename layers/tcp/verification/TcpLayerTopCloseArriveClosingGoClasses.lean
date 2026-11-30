import TcpLayerTopCloseArriveClosingGoStep
import TcpLayerTopCloseArriveClosingGoSyn
import TcpLayerTopCloseArriveClosingGoTiming
import TcpLayerTopCloseArrivePeerFinResidualEcn
import TcpLayerTopCloseArrivePeerFinResidualNonAdv
import TcpLayerTopCloseArrivePeerFinResidualLeafFields
import TcpLayerTopDataGeneralGoSameAckFieldsSlice

/-! # The ACK classes of a CLOSE-WAIT, CLOSING or LAST-ACK row past the ACK check (`TcpLayerTopCloseArriveClosingGoClasses`)

The premises of `TcpLayerTopCloseArriveClosingGoStep.CloseGoInputs` for a CLOSE-WAIT, CLOSING or
LAST-ACK row past the ACK check (`Ctx`), its conclusion at given witnesses (`Out`), and `Out` for
the ACK classes proved on all three states (old row `c`, the ACK check's row `c2`, the ACK lifted
to `ack`):

* `ClassA`: ISS < SND.UNA, outside fast recovery and not entering it, no ECN-Echo cut, an
  advancing ACK (`classA_out`; CUBIC's congestion-avoidance window bound `CubicCaBound` by
  `classA_cubic_ca_bound`).
* `ClassE`: as `ClassA` with SEG.ACK = SND.UNA (`classE_out`).
* `ClassF`: as `ClassA` with SEG.ACK < SND.UNA (`classF_out`).
* `ClassE3` at the third duplicate ACK (`classE3_third_out`): the loss reaction `lossSuffix`
  follows the receive's own reactions.
* `ClassB` on an advancing ACK that takes no SACK entry and no ECN-Echo cut (`classB_adv_out`).

Each is `out_of_parts` (the processed row's `ProcRowOk` by `close_go_procRowOk_reads`, its timing
fields by `close_go_timing_fields`) from the class's `AdvReactionOk`, `cong_sync` and `ecn_sync`,
with the retransmission timer of the processed row (`RetxArmed`) as a premise: on CLOSE-WAIT
`close_go_retransmit_armed_cw`. The remaining classes (SND.UNA = ISS, the SACK entries, the
ECN-Echo cut, fast recovery on an ACK of nothing new) are not here.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopDataHostBurst
open TcpLayerTopDataGeneralOpenBranch
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralGoLog (procInc)
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
open TcpLayerTopDataGeneralGoReact (Reaction ReactionStep)
open TcpLayerTopDataGeneralGoAdvReact (AdvReactionOk burstEs advRest)
open TcpLayerTopDataGeneralGoRttInputs (sampOf rttOf)
open TcpLayerTopDataGeneralGoSameAckFields (eceCut)
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralGoAckObs (ReactEntry)

set_option autoImplicit false

namespace TcpLayerTopCloseArriveClosingGoClasses

/-! ## The premises, the witnesses and the conclusion -/

section Defs

/-- The premises of `CloseGoInputs`, the lifted ACK `ack` and the run's TSval `tv` included. -/
structure Ctx {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : memory.Config) (key : Std.Array U8 32#usize)
    (s s' : Tcp M Bf Rn Rw Ow) (cs : Nat → List (Inc Msg)) (l : List (CallsEv Msg))
    (h : List LayerEv) (now : U64) (at_ : Usize) (c c2 c' : conn.Conn Bf Rn)
    (init : List (Inc Msg)) (inc : Inc Msg) (rs : ReceiveState)
    (net : Network) (bts : Bytes) (arv : Arrival) (m : RecvMore) (sg : arrive.Seg) (bytes : Slice U8)
    (netR : fictionet_proto_tcp.segment.Network) (decoded : fictionet_proto_tcp.segment.Decoded)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8) (ce : Bool)
    (ack : U64) (tv : U32) : Prop where
  rel : TcpTopRel mem laws config key s l h
  reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs
  rows : RowsInv mem laws config key s cs l
  nb : NotBeforeInv mem laws s cs l
  due : DueInv mem laws s cs l
  slot : SlotSome mem s at_ c
  st : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck
  cs_nm : cs (slotRecordId at_ c) = init ++ [inc]
  match0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc
  recs : TcpLayerTopRowsInvPlus.RowRecords (runsLaw laws) c inc
  env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs
  now_eq : c.now.val = (tcpHostForm config.receive_bytes key).clock l now
  recv : Received net bts (.accept arv.segment)
  dec : fictionet_proto_tcp.segment.decode_received netR bytes = ok (.Ok decoded)
  seg_of : arrive.seg_of decoded (Slice.len bytes) = ok sg
  bts_eq : bts = tcpOcts bytes.val
  rep : TcpSegmentRfc.Rep decoded.options arv.segment.options
  disc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false
  no_cross : ∀ x : Rx, x.arrival = arv → crossingSynAck inc.proto x = false
  ce_arv : ce = true → arv.ce = true
  ce_back : arv.ce = true → c.agreed.ecn = .On → ce = true
  net_eq : network inc.pair = some net
  loc : m.localAddress = inc.pair.localSocket.address
  dst : arv.segment.header.dstPort = inc.pair.localSocket.port
  src : arv.segment.header.srcPort = inc.pair.remoteSocket.port
  ret : arv.returnRoute = none
  v1 : rxVerd c arv.segment ≠ .rejectSendAck
  v2 : rxVerd c arv.segment ≠ .dropMissingTs
  rst : arv.segment.header.flags.rst = false
  syn : arv.segment.header.flags.syn = false
  ackf : arv.segment.header.flags.ack = true
  ingress : Lookup.discardsIngress arv = false
  act : ∀ ceHon q samp, ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto
    (openRx c c.now.val bts arv .process ceHon q samp)
  go : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2)
  run : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
      ok (arrive.Reply.None, c')
  clk : s'.clock.val = (tcpHostForm config.receive_bytes key).clock l now
  owed : s'.owed = s.owed
  owed_start : s'.owed_start = s.owed_start
  owed_len : s'.owed_len = s.owed_len
  key_eq : s'.key = s.key
  turn : s'.turn = s.turn
  reports_owed : s'.reports_owed = (s.reports_owed || c.reports.pending || c'.reports.pending)
  advice_owed : s'.advice_owed = s.advice_owed
  deferred_mask : s'.deferred_mask = s.deferred_mask
  deferred_at : s'.deferred_at = s.deferred_at
  count : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
    mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows
  other : ∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
    mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j
  at_row : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows at_ = ok (some c')
  lift : seq.lift_seq c.send.una sg.ack = ok ack
  tsval : conn.Conn.tx_tsval mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst c = ok tv

variable {B E : Type}

/-- The processed decision of `CloseGoInputs`: the CE mark taken in the window with ECN
on, no out-of-order position queued, the run's RTT sample. -/
abbrev xOf (c : conn.Conn B E) (bts : Bytes) (arv : Arrival) (sg : arrive.Seg) (ack : U64)
    (tv : U32) : Rx :=
  openRx c c.now.val bts arv .process (arv.ce && rxInWin c arv.segment && ecnOn c) []
    (sampOf c sg.stamps ack tv)

/-- The record's new last log: the arrival, the receive's own reactions, then `rr`. -/
abbrev incOf (inc : Inc Msg) (x : Rx) (m : RecvMore) (optRtt : Option Nat)
    (optCong : Option CongestionVars) (emit : Bool) (rr : List (Entry Msg)) : Inc Msg :=
  procInc inc (Entry.received x m :: (burstEs x.t optRtt none optCong emit ++ rr))

/-- The call log after the step. -/
abbrev logOf (l : List (CallsEv Msg)) (nm : Nat) (inc : Inc Msg) (x : Rx) (m : RecvMore)
    (optRtt : Option Nat) (optCong : Option CongestionVars) (emit : Bool)
    (rr : List (Entry Msg)) : List (CallsEv Msg) :=
  l ++ procEv nm inc.pair x m :: advRest nm x.t optRtt none optCong emit rr

/-- The conclusion of `CloseGoInputs` at the witnesses `optRtt`, `optCong`, `emit`, `rr`. -/
def Out {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : memory.Config) (key : Std.Array U8 32#usize) (s' : Tcp M Bf Rn Rw Ow)
    (l : List (CallsEv Msg)) (at_ : Usize) (c c' : conn.Conn Bf Rn) (inc : Inc Msg)
    (net : Network) (bts : Bytes) (arv : Arrival) (m : RecvMore) (sg : arrive.Seg) (ack : U64)
    (tv : U32) (optRtt : Option Nat) (optCong : Option CongestionVars) (emit : Bool)
    (rr : List (Entry Msg)) : Prop :=
  (∀ e ∈ rr, Reaction e ∧ e.time = c.now.val) ∧
  ReactionStep config.receive_bytes key net inc.agreed inc.start.isReopened
    (entries inc.log ++ Entry.received (xOf c bts arv sg ack tv) m ::
      burstEs c.now.val optRtt none optCong emit) rr ∧
  AdvReactionOk (tcpLocalConfigOf config.receive_bytes key) net inc.agreed (entries inc.log)
    (xOf c bts arv sg ack tv) m optRtt none optCong emit ∧
  ProcRowOk mem laws config key s'
    (logOf l (slotRecordId at_ c) inc (xOf c bts arv sg ack tv) m optRtt optCong emit rr) at_ c'
    (incOf inc (xOf c bts arv sg ack tv) m optRtt optCong emit rr) ∧
  TcpLayerTopRowRecovery.RtoEst c' (incOf inc (xOf c bts arv sg ack tv) m optRtt optCong emit rr)

/-! The ACK classes (old row `c`, the ACK check's row `c2`, the segment, the lifted ACK). -/

abbrev ClassS (c _c2 : conn.Conn B E) (_sg : arrive.Seg) (_ack : U64) : Prop :=
  c.send.una = c.send.iss

abbrev ClassB (c _c2 : conn.Conn B E) (_sg : arrive.Seg) (_ack : U64) : Prop :=
  c.send.iss.val < c.send.una.val ∧ c.congestion.recovery = .Fast

abbrev ClassC (c c2 : conn.Conn B E) (_sg : arrive.Seg) (ack : U64) : Prop :=
  c.send.iss.val < c.send.una.val ∧ c.congestion.recovery ≠ .Fast ∧
    c2.congestion.recovery = .Fast ∧ c.send.una.val < ack.val

abbrev ClassE3 (c c2 : conn.Conn B E) (_sg : arrive.Seg) (ack : U64) : Prop :=
  c.send.iss.val < c.send.una.val ∧ c.congestion.recovery ≠ .Fast ∧
    c2.congestion.recovery = .Fast ∧ ¬ c.send.una.val < ack.val

abbrev ClassD (c c2 : conn.Conn B E) (sg : arrive.Seg) (_ack : U64) : Prop :=
  c.send.iss.val < c.send.una.val ∧ c.congestion.recovery ≠ .Fast ∧
    c2.congestion.recovery ≠ .Fast ∧ eceCut c sg

abbrev ClassA (c c2 : conn.Conn B E) (sg : arrive.Seg) (ack : U64) : Prop :=
  c.send.iss.val < c.send.una.val ∧ c.congestion.recovery ≠ .Fast ∧
    c2.congestion.recovery ≠ .Fast ∧ ¬ eceCut c sg ∧ c.send.una.val < ack.val

abbrev ClassE (c c2 : conn.Conn B E) (sg : arrive.Seg) (ack : U64) : Prop :=
  c.send.iss.val < c.send.una.val ∧ c.congestion.recovery ≠ .Fast ∧
    c2.congestion.recovery ≠ .Fast ∧ ¬ eceCut c sg ∧ ack.val = c.send.una.val

abbrev ClassF (c c2 : conn.Conn B E) (sg : arrive.Seg) (ack : U64) : Prop :=
  c.send.iss.val < c.send.una.val ∧ c.congestion.recovery ≠ .Fast ∧
    c2.congestion.recovery ≠ .Fast ∧ ¬ eceCut c sg ∧ ack.val < c.send.una.val

/-- The congestion record of a processed row. -/
abbrev congOf (c' : conn.Conn B E) : CongestionVars :=
  ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩

/-- The receive's own reactions after its RTT sample, then the reactions `rr` after them. -/
abbrev es2Of (t : Nat) (optCong : Option CongestionVars) (emit : Bool) (rr : List (Entry Msg)) :
    List (Entry Msg) :=
  TcpLayerTopDataProcBurst.optEntry optCong (Entry.congestion t) ++
    TcpLayerTopDataProcBurst.optCwnd emit t ++ rr

theorem burstEs_split (t : Nat) (optRtt : Option Nat) (optCong : Option CongestionVars)
    (emit : Bool) (rr : List (Entry Msg)) :
    burstEs t optRtt none optCong emit ++ rr =
      TcpLayerTopDataProcBurst.optEntry optRtt (Entry.rtt t) ++ es2Of t optCong emit rr := by
  simp [es2Of, burstEs, TcpLayerTopDataProcBurst.optEntry, List.append_assoc]

theorem es2Of_eq (t : Nat) (optCong : Option CongestionVars) (emit : Bool)
    (rr : List (Entry Msg)) :
    es2Of t optCong emit rr = burstEs t none none optCong emit ++ rr := by
  simp [es2Of, burstEs, TcpLayerTopDataProcBurst.optEntry]

theorem es2Of_nortt (t : Nat) (optCong : Option CongestionVars) (emit : Bool)
    {rr : List (Entry Msg)} (hrr : ∀ e ∈ rr, e.isRtt = false) :
    ∀ e ∈ es2Of t optCong emit rr, e.isRtt = false := by
  intro e he
  rcases List.mem_append.mp he with he | he
  · rcases optCong with _ | cv <;> cases emit <;>
      simp [TcpLayerTopDataProcBurst.optEntry, TcpLayerTopDataProcBurst.optCwnd] at he <;>
      first
      | (subst he; rfl)
      | (rcases he with rfl | rfl <;> rfl)
  · exact hrr e he

/-- The third duplicate ACK (RFC 5681 section 3.2): SEG.ACK = SND.UNA, no text, no FIN, data in
flight, the window last heard and two duplicate ACKs counted outside fast recovery
(`DuplicateFirstGuard`). -/
abbrev Third (c : conn.Conn B E) (sg : arrive.Seg) (ack : U64) : Prop :=
  ack = c.send.una ∧ sg.text = 0#usize ∧ ((sg.flags &&& arrive.FIN) != 0#u8) = false ∧
    c.send.una.val < c.send.max.val ∧ TcpLayerTopCloseArriveUnaSpec.DuplicateFirstGuard c sg.window

/-- The loss reaction holds no RTT sample. -/
theorem lossSuffix_nortt (c c2 : conn.Conn B E) (t : Nat) (reduced : Bool) :
    ∀ e ∈ TcpLayerTopDataGeneralGoReact.lossSuffix c c2 t reduced, e.isRtt = false := by
  intro e he
  unfold TcpLayerTopDataGeneralGoReact.lossSuffix at he
  rcases List.mem_cons.mp he with rfl | he
  · rfl
  rcases List.mem_append.mp he with he | he
  · rw [TcpLayerTopDataProcBurst.optEntry_some, List.mem_singleton] at he
    rw [he]
    rfl
  · cases reduced
    · rw [TcpLayerTopDataProcBurst.optCwnd_false] at he; cases he
    · rw [TcpLayerTopDataProcBurst.optCwnd_true, List.mem_singleton] at he
      rw [he]
      rfl

/-- A 32-bit value is below 2 ^ 32. -/
theorem u32_val_lt (x : U32) : x.val < 4294967296 := by
  have := x.hBounds; scalar_tac

/-- A FIN bit clear in the flag octet is a clear FIN flag on the wire segment. -/
theorem fin_flag_false {sg : arrive.Seg} {s : Segment} (hseg : SegRel sg s)
    (h : ((sg.flags &&& arrive.FIN) != 0#u8) = false) : s.header.flags.fin = false := by
  have hfl : s.header.flags = Flags.ofNat sg.flags.val := hseg.flags
  obtain ⟨r, hr, hp⟩ := TcpLayerAcceptable.ok_of_spec (TcpLayerArrive.has_spec sg.flags arrive.FIN)
  rw [TcpLayerArrive.has_fin] at hr
  have hvr : (Flags.ofNat sg.flags.val).fin = r := TcpLayerArrive.ok_inj hr
  have hz : (sg.flags &&& arrive.FIN) = 0#u8 := by simpa using h
  have h0 : sg.flags.val &&& arrive.FIN.val = 0 := by
    have h1 := congrArg UScalar.val hz
    rw [UScalar.val_and] at h1
    exact h1
  rw [hfl, hvr, hp]
  simp only [decide_eq_false_iff_not, not_not]
  exact h0

#print axioms fin_flag_false

/-- The retransmission timer of a processed row with data outstanding (RFC 6298 section 5.1,
`DueInv.unacked_retransmit_armed`), the premise `hretx` of `close_go_procRowOk_reads`. -/
abbrev RetxArmed (c' : conn.Conn B E) (clock : U64) : Prop :=
  c'.send.una.val < c'.send.max.val →
    c'.timers.retransmit ≠ seq.FAR ∨ RtoProgressClock c' clock ∨
      c'.state = .Listen

/-- CUBIC's congestion-avoidance window bound (`cwnd > ssthresh`) for a processed row that grew
its window: at most one SMSS of growth or inside `cubicCaBounds`, and inside its first bound. -/
abbrev CubicCaBound (c c' : conn.Conn B E) (inc : Inc Msg) (x : Rx) (m : RecvMore)
    (optRtt : Option Nat) : Prop :=
  c.settings.algorithm = .Cubic → c.congestion.ssthresh.val < c.congestion.cwnd.val →
    c.congestion.cwnd.val < c'.congestion.cwnd.val →
      (c'.congestion.cwnd.val ≤ c.congestion.cwnd.val + c.congestion.mss.val ∨
        c'.congestion.cwnd.val ≤ (cubicCaBounds inc.agreed
          (entries inc.log ++ Entry.received x m ::
            TcpLayerTopDataGeneralGoAdvCong.headEs x.t optRtt none)).2) ∧
      c'.congestion.cwnd.val ≤ (cubicCaBounds inc.agreed
          (entries inc.log ++ Entry.received x m ::
            TcpLayerTopDataGeneralGoAdvCong.headEs x.t optRtt none)).1

/-- The SACK arguments the run hands the ACK check (`TcpLayerTopCloseArriveClosingGo.runSack_arg`):
the decoded blocks and their count, or no block when SACK is off or the segment carries none. -/
abbrev SackArg (c : conn.Conn B E) (decoded : fictionet_proto_tcp.segment.Decoded)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8) : Prop :=
  (sack = decoded.options.sack ∧ sack_len = decoded.options.sack_len) ∨
    (sack_len = 0#u8 ∧ (c.agreed.sack = conn.Sack.Off ∨ decoded.options.sack_len = 0#u8))

/-- A clear FIN flag on the wire segment is a clear FIN bit in the flag octet. -/
theorem fin_u8_false {sg : arrive.Seg} {s : Segment} (hseg : SegRel sg s)
    (h : s.header.flags.fin = false) : ((sg.flags &&& arrive.FIN) != 0#u8) = false := by
  have h1 := TcpLayerArrive.has_fin sg.flags
  rw [TcpLayerTopCloseArriveSpec.arrive_has_spec] at h1
  exact (TcpLayerArrive.ok_inj h1).trans (by rw [← hseg.flags]; exact h)

end Defs

/-! ## The classes -/

section Classes

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize}
  {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
  {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
  {init : List (Inc Msg)} {inc : Inc Msg} {rs : ReceiveState}
  {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
  {netR : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
  {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
  {ack : U64} {tv : U32}

set_option hygiene false in
local notation "CTX" => Ctx mem laws config key s s' cs l h now at_ c c2 c' init inc rs net bts arv
  m sg bytes netR decoded sack sack_len ce ack tv

set_option hygiene false in
local notation "OUT" => Out mem laws config key s' l at_ c c' inc net bts arv m sg ack tv

set_option hygiene false in
local notation "X" => xOf c bts arv sg ack tv

set_option hygiene false in
local notation "NM" => slotRecordId at_ c

/-- The verdict of `CloseGoInputs`: acceptable, or outside the window with the zero-window
allowance (`TcpLayerTopDataArriveQuietResidual.outsideWindow_zeroWindow_of_actionOk`). -/
theorem ctx_verd (H : CTX) :
    rxVerd c arv.segment = .accept ∨
      (rxVerd c arv.segment = .outsideWindow ∧ rxRcvWnd c = 0 ∧
        ((arv.segment.header.seq = rxRcvNxt c ∧
            (arv.segment.header.flags.ack = true ∨ arv.segment.header.flags.urg = true)) ∨
         (arv.segment.header.seq = rxRcvNxt c + 1 ∧ arv.segment.header.flags.ack = true))) := by
  rcases TcpLayerTopDataArriveQuietResidual.rxVerd_accept_or_outsideWindow c arv.segment H.v1 H.v2
    with h0 | h0
  · exact Or.inl h0
  · exact Or.inr ⟨h0, TcpLayerTopDataArriveQuietResidual.outsideWindow_zeroWindow_of_actionOk
      (config := config) (key := key) H.env c.now.val bts arv false [] none (H.act false [] none) h0
      H.rst H.syn H.ackf⟩

theorem ctx_recv_fin (H : CTX) : c.recv.fin = true := by
  rcases H.st with h0 | h0 | h0
  · exact H.recs.2.1.recv_fin_state.1 h0
  · exact TcpLayerTopCloseArriveClosingHost.closing_recv_fin H.match0 h0
  · exact TcpLayerTopCloseArriveClosingGoStep.lastAck_recv_fin H.match0 h0


/-- A CLOSE-WAIT row has not sent our FIN (`closeWait_fin_not_sent`). -/
theorem ctx_cw_fin (H : CTX) : c.state = .CloseWait → ∀ at' : U64, c.send.fin ≠ .Sent at' :=
  fun hcw => TcpLayerTopCloseArriveClosingGoTailAny.closeWait_fin_not_sent H.match0 hcw
    (ctx_recv_fin H)

/-- **The third duplicate ACK enters fast recovery** on a CLOSING or LAST-ACK row with ISS <
SND.UNA: the ACK stage's duplicate outcome (`close_go_stage`, `AckDuplicateOutcome`) under
`DuplicateFirstGuard`, which the ACK check's row keeps. -/
theorem close_go_third_fast (H : CTX) (hiu : c.send.iss.val < c.send.una.val) {ack0 : U64}
    (hl0 : seq.lift_seq c.send.una sg.ack = ok ack0)
    (hthird : ack0 = c.send.una ∧ sg.text = 0#usize ∧ ((sg.flags &&& arrive.FIN) != 0#u8) = false ∧
      c.send.una.val < c.send.max.val ∧
      TcpLayerTopCloseArriveUnaSpec.DuplicateFirstGuard c sg.window) :
    c2.congestion.recovery = .Fast := by
  obtain ⟨atUna, empty, noFin, flight, guard⟩ := hthird
  obtain ⟨hseg, -, -, -⟩ := TcpLayerTopDataGeneralGo.segRel_of_take H.dec H.seg_of
    (by rw [← H.bts_eq]; exact H.recv) H.rep
  have hcwfin : c.state = .CloseWait → ∀ at' : U64, c.send.fin ≠ .Sent at' := by
    exact ctx_cw_fin H
  obtain ⟨ack1, r, hl1, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hdup⟩ :=
    TcpLayerTopCloseArriveClosingGoTiming.close_go_stage (bufLaw laws) (runsLaw laws) H.env
      (H.st) (ctx_recv_fin H) hcwfin hseg H.rst H.syn H.ackf (ctx_verd H) H.go H.run
  rw [hl0] at hl1
  obtain rfl := TcpLayerArrive.ok_inj hl1
  obtain ⟨before, bu, bm, bi, -, hg, hout, hc2, -⟩ := hdup (by rw [atUna]; exact Nat.lt_irrefl _)
  rw [hc2]
  refine (hout.2.2.2.1 ?_ (hg.mpr guard)).2.2.2.2.1
  simp only [TcpLayerTopCloseArriveAckSyncSpec.duplicateAckTest, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨⟨by rw [bu]; exact atUna, empty⟩, by simp [noFin]⟩, ?_⟩, ?_⟩
  · rw [bm, bu]; exact flight
  · rw [bu, bi]; exact hiu

/-- **The Karn marker an advancing ACK clears is covered** (`w_karn_covered` of
`close_go_timing_fields` on a CLOSING or LAST-ACK row; the ESTABLISHED twin is
`TcpLayerTopDataGeneralGoRttInputs.karn_covered_open`). -/
theorem close_go_karn_covered (H : CTX) (hiu : c.send.iss.val < c.send.una.val) :
    ∀ ack0 : U64, seq.lift_seq c.send.una sg.ack = ok ack0 → c.send.una.val < ack0.val →
      c'.agreed.stamps = .Off → c'.karn.active = false → c.karn.active = true →
      c.karn.seq.val ≤ ack0.val := by
  intro ack0 hl0 hadv off cleared wasActive
  obtain ⟨hseg, -, -, -⟩ := TcpLayerTopDataGeneralGo.segRel_of_take H.dec H.seg_of
    (by rw [← H.bts_eq]; exact H.recv) H.rep
  have hcwfin : c.state = .CloseWait → ∀ at' : U64, c.send.fin ≠ .Sent at' := by
    exact ctx_cw_fin H
  have hst3 : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck := H.st
  obtain ⟨ack1, r, hl1, hack_le, -, -, -, -, -, -, hagreed, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTiming.close_go_stage (bufLaw laws) (runsLaw laws) H.env
      hst3 (ctx_recv_fin H) hcwfin hseg H.rst H.syn H.ackf (ctx_verd H) H.go H.run
  rw [hl0] at hl1
  obtain rfl := TcpLayerArrive.ok_inj hl1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hshape, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.close_tail_any (bufLaw laws) (runsLaw laws) H.env hst3
      (ctx_recv_fin H) hseg H.rst H.syn H.ackf (ctx_verd H) H.go H.run
  have hkarn : c'.karn = c2.karn := by rw [hshape]
  have offBefore : c.agreed.stamps = .Off := by rw [← hagreed]; exact off
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := H.env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  have hst6 : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
      c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck := by
    rcases H.st with h0 | h0 | h0 <;> simp [h0]
  have kept := TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_karn_kept _ _ _ _
    (bufLaw laws) (runsLaw laws) c sg sack sack_len ack0 H.env.cold H.env.send_buf H.env.sacked
    H.env.iss_lo
    (by have := H.env.iss_le_una; have := H.env.una_le_max; have := H.env.max_lim; omega)
    H.env.iss_le_una H.env.una_le_max (le_of_lt H.env.max_lim)
    (by have := H.env.una_le_max; have := H.env.max_lim; omega) H.env.next_lim H.env.send_shift
    H.env.cong H.env.rtt_valid H.env.rtt_bounded hflight c2 hst6 hiu hadv hack_le hl0 H.go
  by_contra covered
  have active := kept offBefore wasActive (Nat.lt_of_not_le covered)
  rw [← hkarn, cleared] at active
  cases active

/-- Outside fast recovery after the ACK check the arrival is no third duplicate ACK
(`close_go_third_fast`), so no loss reaction follows the receive's own. -/
theorem no_third (H : CTX) (hiu : c.send.iss.val < c.send.una.val)
    (hnf2 : c2.congestion.recovery ≠ .Fast) (optCong : Option CongestionVars) (emit : Bool) :
    ∀ ack0 : U64, seq.lift_seq c.send.una sg.ack = ok ack0 → ¬ c.send.una.val < ack0.val →
      (ack0 = c.send.una ∧ sg.text = 0#usize ∧ ((sg.flags &&& arrive.FIN) != 0#u8) = false ∧
        c.send.una.val < c.send.max.val ∧
        TcpLayerTopCloseArriveUnaSpec.DuplicateFirstGuard c sg.window) →
      ∃ (optUrg : Option Nat) (reduced : Bool),
        es2Of (X).t optCong emit [] = TcpLayerTopDataProcBurst.optEntry optUrg
          (fun n => Entry.report c.now.val (.urgent n)) ++
          TcpLayerTopDataGeneralGoReact.lossSuffix c c2 c.now.val reduced :=
  fun _ hl0 _ h3 => absurd (close_go_third_fast H hiu hl0 h3) hnf2

/-- The retransmission timer of the processed CLOSE-WAIT row with data outstanding
(`TcpLayerTopCloseArriveClosingGoTiming.closeWait_go_retransmit_armed`). -/
theorem close_go_retransmit_armed_cw (H : CTX) (hcw : c.state = .CloseWait) :
    RetxArmed c' s'.clock := by
  intro hlt
  obtain ⟨hseg, -, -, -⟩ := TcpLayerTopDataGeneralGo.segRel_of_take H.dec H.seg_of
    (by rw [← H.bts_eq]; exact H.recv) H.rep
  have hft : HasFourTuple c.state := by rw [hcw]; trivial
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, o_rhi, -⟩ :=
    (H.rows.slot_wf at_ c H.slot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
  have hs_le : s.clock.val ≤ s'.clock.val := by
    rw [H.clk, H.rel.clock_inv.clock_eq]
    exact TcpLayerTopDataKept.latest_le_clock l now
  exact TcpLayerTopCloseArriveClosingGoTiming.closeWait_go_retransmit_armed (bufLaw laws)
    (runsLaw laws) H.env H.match0 hcw (ctx_recv_fin H) hseg H.rst H.syn H.ackf (ctx_verd H) H.go
    H.run
    (H.due.unacked_retransmit_armed at_ c inc
      ⟨H.slot, (by rw [hcw]; intro h0; cases h0), (by rw [H.cs_nm]; simp), H.match0⟩)
    (H.rel.clock_inv.row_ecn_hold_clock at_ c H.slot) o_rhi hs_le
    (by rw [H.now_eq, H.clk]) hlt

/-- **The retransmission timer of the processed CLOSING or LAST-ACK row with data
outstanding** (`unacked_retransmit_armed`, RFC 6298 section 5.1): the old row's clause
(`DueInv.unacked_retransmit_armed`) through
`TcpLayerTopCloseArriveClosingGoTiming.closing_go_retransmit_armed`, our FIN at
SND.MAX - 1 (`close_fin_flight`). -/
theorem close_go_retransmit_armed_closing (H : CTX)
    (hcl : c.state = .Closing ∨ c.state = .LastAck) : RetxArmed c' s'.clock := by
  intro hlt
  obtain ⟨hseg, -, -, -⟩ := TcpLayerTopDataGeneralGo.segRel_of_take H.dec H.seg_of
    (by rw [← H.bts_eq]; exact H.recv) H.rep
  have hft : HasFourTuple c.state := by rcases hcl with h0 | h0 <;> rw [h0] <;> trivial
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, o_rhi, -⟩ :=
    (H.rows.slot_wf at_ c H.slot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
  have hs_le : s.clock.val ≤ s'.clock.val := by
    rw [H.clk, H.rel.clock_inv.clock_eq]
    exact TcpLayerTopDataKept.latest_le_clock l now
  have hfin_flight : ∀ at' : U64, c.send.fin = .Sent at' →
      c.send.una.val ≤ at'.val ∧ at'.val + 1 = c.send.max.val :=
    TcpLayerTopDataGeneralGoTakesText.close_fin_flight H.reads H.rows H.slot H.cs_nm H.match0
      (hcl.elim Or.inl (fun h0 => Or.inr (Or.inl h0)))
  exact TcpLayerTopCloseArriveClosingGoTiming.closing_go_retransmit_armed (bufLaw laws)
    (runsLaw laws) H.env hcl (ctx_recv_fin H) hseg H.rst H.syn H.ackf (ctx_verd H) H.go H.run
    hfin_flight
    (H.due.unacked_retransmit_armed at_ c inc
      ⟨H.slot, (by rcases hcl with h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1),
        (by rw [H.cs_nm]; simp), H.match0⟩)
    (H.rel.clock_inv.row_ecn_hold_clock at_ c H.slot) o_rhi hs_le
    (by rw [H.now_eq, H.clk]) hlt

/-- The retransmission timer of the processed row with data outstanding: on CLOSE-WAIT
`close_go_retransmit_armed_cw`, on CLOSING / LAST-ACK `close_go_retransmit_armed_closing`. -/
theorem close_go_retransmit_armed (H : CTX) : RetxArmed c' s'.clock := by
  rcases H.st with hcw | hcl
  · exact close_go_retransmit_armed_cw H hcw
  · exact close_go_retransmit_armed_closing H hcl

/-- **The assembly of `Out` for a class whose reactions after the receive's own are `rr`**
(ISS < SND.UNA; `rr = []` for classes A, E and F, the loss reaction at a third duplicate ACK,
`hthird`, which classes A, E and F discharge by `close_go_third_fast`): `ProcRowOk` of the
processed row by `TcpLayerTopCloseArriveClosingGoSyn.close_go_procRowOk_reads`, its RTT,
retransmission and timestamp fields by `TcpLayerTopCloseArriveClosingGoTiming.close_go_timing_fields`
(no third duplicate: it would put `c2` in fast recovery, `close_go_third_fast`), `no_pending_obl`
by `TcpLayerTopCloseArriveClosingGoReplies.close_go_no_pending_obl`, the ECN hold by
`close_go_ecn_hold_clock`, from the class's `AdvReactionOk`, `cong_sync` and `ecn_sync`. -/
theorem out_of_parts (H : CTX) (hiu : c.send.iss.val < c.send.una.val)
    (hretx : RetxArmed c' s'.clock)
    (optCong : Option CongestionVars) (emit : Bool) (rr : List (Entry Msg))
    (hrs : ∀ e ∈ rr, Reaction e ∧ e.time = c.now.val)
    (hrs_rtt : ∀ e ∈ rr, e.isRtt = false)
    (hsingle : c'.cc.cubic.epoch_active = true →
      ((burstEs (X).t (rttOf c sg.stamps ack tv) none optCong emit ++ rr).filter
      Entry.isCongestion).length ≤ 1)
    (hstep : ReactionStep config.receive_bytes key net inc.agreed inc.start.isReopened
      (entries inc.log ++ Entry.received X m ::
        burstEs c.now.val (rttOf c sg.stamps ack tv) none optCong emit) rr)
    (hthird : ∀ ack0 : U64, seq.lift_seq c.send.una sg.ack = ok ack0 →
      ¬ c.send.una.val < ack0.val →
      (ack0 = c.send.una ∧ sg.text = 0#usize ∧ ((sg.flags &&& arrive.FIN) != 0#u8) = false ∧
        c.send.una.val < c.send.max.val ∧
        TcpLayerTopCloseArriveUnaSpec.DuplicateFirstGuard c sg.window) →
      ∃ (optUrg : Option Nat) (reduced : Bool),
        es2Of (X).t optCong emit rr = TcpLayerTopDataProcBurst.optEntry optUrg
          (fun n => Entry.report c.now.val (.urgent n)) ++
          TcpLayerTopDataGeneralGoReact.lossSuffix c c2 c.now.val reduced)
    (hreact : AdvReactionOk (tcpLocalConfigOf config.receive_bytes key) net inc.agreed
      (entries inc.log) X m (rttOf c sg.stamps ack tv) none optCong emit)
    (hcong : Fld.cong_sync.holds (bufLaw laws) (runsLaw laws)
      (logOf l NM inc X m (rttOf c sg.stamps ack tv) optCong emit rr) NM c'
      (incOf inc X m (rttOf c sg.stamps ack tv) optCong emit rr))
    (hecn : Fld.rto_sync.holds (bufLaw laws) (runsLaw laws)
      (logOf l NM inc X m (rttOf c sg.stamps ack tv) optCong emit rr) NM c'
      (incOf inc X m (rttOf c sg.stamps ack tv) optCong emit rr) →
      Fld.ecn_sync.holds (bufLaw laws) (runsLaw laws)
      (logOf l NM inc X m (rttOf c sg.stamps ack tv) optCong emit rr) NM c'
      (incOf inc X m (rttOf c sg.stamps ack tv) optCong emit rr)) :
    OUT (rttOf c sg.stamps ack tv) optCong emit rr := by
  have hRows := H.rows
  have hlast : (cs (slotRecordId at_ c)).getLast? = some inc := by rw [H.cs_nm]; simp
  have hmem : inc ∈ cs (slotRecordId at_ c) := List.mem_of_getLast? hlast
  have hrec := H.recs.1
  have hreads := H.recs.2.1
  obtain ⟨hseg, -, -, -⟩ := TcpLayerTopDataGeneralGo.segRel_of_take H.dec H.seg_of
    (by rw [← H.bts_eq]; exact H.recv) H.rep
  have hst3 : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck := H.st
  have hst6 : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
      c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck := by
    rcases H.st with h0 | h0 | h0 <;> simp [h0]
  have hft : HasFourTuple c.state := by rcases H.st with h0 | h0 | h0 <;> rw [h0] <;> trivial
  have hnss : c.state ≠ .SynSent := by
    rcases H.st with h0 | h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1
  have hrfin := ctx_recv_fin H
  have hverd := ctx_verd H
  -- the old row's facts
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hle_rcv, -, -, -, -, -, -, o_rhi, -⟩ :=
    (hRows.slot_wf at_ c H.slot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
  have hiss_max := TcpLayerTopDataGeneralEnvTrace.iss_lt_max_of_slot hRows H.reads H.slot hst6
    hlast H.match0
  obtain ⟨_, -, -, htr⟩ := (H.reads.1 (slotRecordId at_ c) H.match0.in_names).2.2.2.2.2.2.2.2 inc
    hmem
  have hshift := TcpLayerTopDataGeneralEnvTrace.snd_shift_of_slot H.reads hst6 hlast H.match0 hiu
    H.env.una_le_max
  have hfin_flight : ∀ at' : U64, c.send.fin = .Sent at' →
      c.send.una.val ≤ at'.val ∧ at'.val + 1 = c.send.max.val := by
    rcases H.st with h0 | h0 | h0
    · exact fun at' hs => absurd hs (ctx_cw_fin H h0 at')
    · exact TcpLayerTopDataGeneralGoTakesText.close_fin_flight H.reads hRows H.slot H.cs_nm H.match0
        (Or.inl h0)
    · exact TcpLayerTopDataGeneralGoTakesText.close_fin_flight H.reads hRows H.slot H.cs_nm H.match0
        (Or.inr (Or.inl h0))
  -- no out-of-order position is queued after the peer's FIN
  obtain ⟨rs1, hrs1, -, hrfd, -⟩ := H.match0.rcv_sync hft hnss
  rw [H.env.rcv] at hrs1
  obtain rfl := Option.some.inj hrs1
  have hq0 : rs.queued = [] :=
    TcpLayerTopCloseArriveTwSpec.receiveState_queued_empty_of_finDone
      htr.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2 H.env.rcv (hrfd.trans hrfin)
  -- the clocks and the ECN hold
  have hs_le : s.clock.val ≤ s'.clock.val := by
    rw [H.clk, H.rel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
  have hnow' : c.now.val ≤ s'.clock.val := by rw [H.now_eq, H.clk]
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, t_rhi, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTimers.close_go_timer_clauses hRows H.nb H.slot H.cs_nm H.match0
      H.env hst3 hrfin hseg H.rst H.syn H.ackf hverd H.go H.run hs_le
  have hecn_hold_clock : EcnHoldClock c' s'.clock :=
    TcpLayerTopCloseArriveClosingGoTiming.close_go_ecn_hold_clock (bufLaw laws) (runsLaw laws) H.env
      hst3 hrfin hseg H.rst H.syn H.ackf hverd H.go H.run
      (H.rel.clock_inv.row_ecn_hold_clock at_ c H.slot) o_rhi t_rhi hs_le hnow'
  -- the reaction's entries and the call log after `l`
  have hes0 : ∀ e ∈ burstEs (X).t (rttOf c sg.stamps ack tv) none optCong emit ++ rr, ReactEntry e :=
    TcpLayerTopCloseArrivePeerFinResidual.burstEs_react hrs
  have hes2 : ∀ e ∈ es2Of (X).t optCong emit rr, ReactEntry e := by
    rw [es2Of_eq]; exact TcpLayerTopCloseArrivePeerFinResidual.burstEs_react hrs
  have hes1 : ∀ e ∈ TcpLayerTopDataProcBurst.optEntry (rttOf c sg.stamps ack tv) (Entry.rtt (X).t) ++
      es2Of (X).t optCong emit rr, ReactEntry e := by
    rw [← burstEs_split]; exact hes0
  have hrest_log : toHostLog (advRest NM (X).t (rttOf c sg.stamps ack tv) none optCong emit rr) =
      (burstEs (X).t (rttOf c sg.stamps ack tv) none optCong emit ++ rr).map
        fun e => HostEv.conn NM (TcpLayerTopDataGeneralGoReads.reactTag e) :=
    TcpLayerTopDataGeneralGoAdvReact.toHostLog_advRest NM (X).t (rttOf c sg.stamps ack tv) none
      optCong emit rr
  have hr_names : ∀ n ∈ names (toHostLog (procEv NM inc.pair X m ::
      advRest NM (X).t (rttOf c sg.stamps ack tv) none optCong emit rr)), n = NM := by
    intro n hn
    simp only [toHostLog, procEv, names, List.mem_cons] at hn
    rcases hn with hn | hn
    · exact hn
    · rw [hrest_log] at hn
      exact TcpLayerTopDataGeneralGoAdvRow.names_react _ _ _ hn
  -- the host reads the record's new log with no endpoint obligation pending
  have hrq : ReceiveQueueOk inc.agreed inc.proto X := by
    unfold ReceiveQueueOk
    split
    · rfl
    · intro y hy; cases hy
  obtain ⟨hsamp, -⟩ := TcpLayerTopDataGeneralGoRttInputs.open_rtt_inputs (config := config)
    (key := key) hRows H.slot H.match0 H.env hseg H.rst H.syn H.ackf H.net_eq H.dst H.src H.go
    H.lift H.tsval
  have hrecvx : RecvOk net (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto X :=
    TcpLayerTopDataGeneralGoTextRecv.recvOk_go config.receive_bytes key net H.env c.now.val bts arv
      H.recv rfl H.disc H.v2 H.rst H.syn H.ackf (arv.ce && rxInWin c arv.segment)
      (fun h0 => by simp only [Bool.and_eq_true] at h0; exact h0.1)
      (fun h0 hacc _ => by simp [h0, rxInWin_of_accept hacc])
      (fun h0 => (H.match0.ecn_sync hft).2.2.1 h0 H.env.peer_syn) [] (sampOf c sg.stamps ack tv)
      (H.act _ _ _) hrq (hsamp bts (arv.ce && rxInWin c arv.segment && ecnOn c) [])
  have hnpo := TcpLayerTopCloseArriveClosingGoReplies.close_go_no_pending_obl (m := m) H.rel H.reads
    hRows H.slot hst3 hrfin H.cs_nm H.match0 H.env H.now_eq H.net_eq H.loc H.dst H.src
    (fun h => by simp [H.ret] at h) H.syn
    H.ingress (arv.ce && rxInWin c arv.segment && ecnOn c) [] (sampOf c sg.stamps ack tv) hrecvx
    hreads.shift_off (rttOf c sg.stamps ack tv) optCong emit hreact rr hrs hstep
    (logOf l NM inc X m (rttOf c sg.stamps ack tv) optCong emit rr) NM c'
  -- the timing fields
  have htime : ∀ e ∈ entries inc.log, e.time ≤ c.now.val := by
    have htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ c.now.val := by
      intro ev hev te hte
      have h1 := H.rel.clock_inv.host_time_le ev hev te hte
      have h2 : s.clock.val ≤ (tcpHostForm config.receive_bytes key).clock l now := by
        rw [H.rel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
      rw [H.now_eq]; omega
    exact TcpLayerTopRecoverable.entries_time_le_of_hostReads H.reads htimeH H.match0.in_names inc
      hmem
  have w_rtt_native : ∀ ack0 : U64, seq.lift_seq c.send.una sg.ack = ok ack0 →
      c.send.una.val < ack0.val → ∀ tv0 : U32, conn.Conn.tx_tsval
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c =
          ok tv0 →
      rttOf c sg.stamps ack tv =
        (TcpLayerTopCloseArriveAckSpec.ackRttSample c sg.stamps ack0 tv0).map
          fun sample => sample.acknowledged_at.val - sample.sent_at.val := by
    intro ack0 hl0 hadv0
    rw [H.lift] at hl0
    obtain rfl := TcpLayerArrive.ok_inj hl0
    exact TcpLayerTopDataGeneralGoRttInputs.w_rtt_native_of hadv0 H.tsval
  have w_rtt_stay : ∀ ack0 : U64, seq.lift_seq c.send.una sg.ack = ok ack0 →
      ¬ c.send.una.val < ack0.val → rttOf c sg.stamps ack tv = none := by
    intro ack0 hl0 hadv0
    rw [H.lift] at hl0
    obtain rfl := TcpLayerArrive.ok_inj hl0
    unfold TcpLayerTopDataGeneralGoRttInputs.rttOf
    simp [hadv0]
  have hcfg := (TcpLayerTopTimersTickCloseRow.tick_premises
    (TcpLayerTopTimersTickSlot.slotInv_of_invs H.rel.clock_inv H.rel.host_queue hRows H.nb H.due
      H.slot) hft).2.2.2.2.1
  have hsnd := TcpLayerTopCloseArriveClosingGoFields.close_go_snd_sync (bufLaw laws) (runsLaw laws)
    (l' := logOf l NM inc X m (rttOf c sg.stamps ack tv) optCong emit rr) (nm' := NM) (m := m)
    (x := X) H.env H.match0 hst3 hrfin (Or.inl hiu) hshift hseg H.rst H.syn H.ackf hverd rfl rfl
    H.go H.run hes1
  have hthird : ∀ ack0 : U64, seq.lift_seq c.send.una sg.ack = ok ack0 →
      ¬ c.send.una.val < ack0.val →
      (ack0 = c.send.una ∧ sg.text = 0#usize ∧ ((sg.flags &&& arrive.FIN) != 0#u8) = false ∧
        c.send.una.val < c.send.max.val ∧
        TcpLayerTopCloseArriveUnaSpec.DuplicateFirstGuard c sg.window) →
      ∃ (optUrg : Option Nat) (reduced : Bool),
        es2Of (X).t optCong emit rr = TcpLayerTopDataProcBurst.optEntry optUrg
          (fun n => Entry.report c.now.val (.urgent n)) ++
          TcpLayerTopDataGeneralGoReact.lossSuffix c c2 c.now.val reduced :=
    hthird
  obtain ⟨t_ts, t_rto, t_ls, t_rt, t_rs, t_karn, t_est⟩ :=
    TcpLayerTopCloseArriveClosingGoTiming.close_go_timing_fields (bufLaw laws) (runsLaw laws)
      (l' := logOf l NM inc X m (rttOf c sg.stamps ack tv) optCong emit rr) (nm' := NM) (m := m)
      (x := X) (t := (X).t) (es2 := es2Of (X).t optCong emit rr) H.env H.match0 hst3 hrfin hle_rcv
      hseg H.rst H.syn H.ackf hverd rfl H.go H.run hiss_max htr.1 hes2
      (es2Of_nortt (X).t optCong emit hrs_rtt)
      hfin_flight htime w_rtt_native w_rtt_stay (close_go_karn_covered H hiu) hcfg
      (hrec.rto_est_sync hft) hsnd (fun a0 h1 h2 _ h3 => hthird a0 h1 h2 h3)
  rw [← burstEs_split] at t_ts t_rto t_ls t_rt t_rs t_karn t_est
  unfold Out
  refine ⟨hrs, hstep, hreact, ?_, fun _ => t_est⟩
  exact TcpLayerTopCloseArriveClosingGoSyn.close_go_procRowOk_reads (x := X) H.reads hRows H.nb
    H.due H.slot
    H.cs_nm H.match0 H.env hst3 hrfin hseg H.rst H.syn H.ackf hverd rfl rfl rfl rfl rfl hq0.symm H.go
    H.run hes0 hs_le hr_names
    (fun hcw hlt => TcpLayerTopCloseArriveClosingGoTiming.closeWait_go_rto_armed (bufLaw laws)
      (runsLaw laws) H.env H.match0 hcw hrfin hseg H.rst H.syn H.ackf hverd H.go H.run
      (TcpLayerTopCloseArriveClosingGoRest.close_go_old_rto H.reads hRows H.due H.slot H.cs_nm
        H.match0 H.env hst3)
      (H.rel.clock_inv.row_ecn_hold_clock at_ c H.slot) o_rhi hs_le hnow' hlt)
    hretx hreads hnpo ⟨t_ts, hcong, hecn t_rto, t_rs, t_rto, t_rt, t_ls, t_karn⟩ hecn_hold_clock
    (Or.inl hiu) hsingle
    (TcpLayerTopDataArriveQuietInputs.est_adv_saved_loss_flight H.reads H.cs_nm H.match0 hft (by
      unfold established
      rw [H.env.peer_syn, (H.match0.snd_sync hft (hiu.trans_le H.env.una_le_max)).2.2.2.1,
        decide_eq_true hiu]
      rfl))

/-! ### Class A: an advancing ACK outside fast recovery, no SACK entry, no ECN-Echo cut -/

open TcpLayerTopDataGeneralGoSameAckCong (ColdKeep) in
/-- **The ACK check and receive tail of class A**: the receive tail keeps the ACK check's
congestion state, send side, ends, agreed options, cold loss fields and ACK-window fields
(`close_tail_any`), and the processed receive moves the native and the spec's SND.UNA to the
lifted ACK (`close_go_snd_sync`). -/
theorem adv_tail (H : CTX) (hiu : c.send.iss.val < c.send.una.val)
    (hadv : c.send.una.val < ack.val) :
    c'.congestion = c2.congestion ∧
      (sndState inc.agreed (inc.proto ++ [.received X])).una = UInt32.ofNat ack.val ∧
      ack.val ≤ c.send.max.val ∧ c'.ends = c2.ends ∧
      c'.has_rx_ack_window = c2.has_rx_ack_window ∧
      c'.last_rx_ack_window = c2.last_rx_ack_window ∧ c'.send = c2.send ∧
      c'.agreed = c2.agreed ∧ ColdKeep c2 c' ∧ c'.send.una = ack := by
  have hlast : (cs (slotRecordId at_ c)).getLast? = some inc := by rw [H.cs_nm]; simp
  obtain ⟨hseg, -, -, -⟩ := TcpLayerTopDataGeneralGo.segRel_of_take H.dec H.seg_of
    (by rw [← H.bts_eq]; exact H.recv) H.rep
  have hst3 : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck := H.st
  have hrfin := ctx_recv_fin H
  have hverd := ctx_verd H
  -- the receive tail keeps the ACK check's row's state, send side and congestion state
  obtain ⟨-, hst2, hst', -, -, -, -, -, hsend', hagr', -, -, -, -, -, -, -, hshape, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.close_tail_any (bufLaw laws) (runsLaw laws) H.env hst3
      hrfin hseg H.rst H.syn H.ackf hverd H.go H.run
  have hkeep : c'.congestion = c2.congestion := by rw [hshape]
  -- the ACK check's send side
  have hfl : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := H.env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨a0, st0, r0, hs0, hl0, ho0, hi0, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sack_len H.env.state H.env.cold H.env.send_buf
      H.env.sacked H.env.iss_lo
      (by have := H.env.iss_le_una; have := H.env.una_le_max; have := H.env.max_lim; omega)
      H.env.iss_le_una H.env.una_le_max (le_of_lt H.env.max_lim)
      (by have := H.env.una_le_max; have := H.env.max_lim; omega) H.env.next_lim H.env.send_shift
      H.env.cong H.env.rtt_valid H.env.rtt_bounded hfl
  rw [H.go] at hs0
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hs0)
  rw [H.lift] at hl0
  obtain rfl := TcpLayerArrive.ok_inj hl0
  have hrng : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
    by_contra hn; cases (ho0 (by omega)).1
  have iss2 : c2.send.iss = c.send.iss := (hi0 hrng).2.2.2.2.2.2.2.2.2.1
  have una2 : c2.send.una = (if c.send.una.val < ack.val then ack else c.send.una) :=
    (hi0 hrng).2.2.2.2.2.2.2.2.2.2.1
  have max2 : c2.send.max = c.send.max := (hi0 hrng).2.2.2.2.2.2.2.2.2.2.2.1
  have hc'una : c'.send.una = ack := by rw [hsend', una2]; simp [hadv]
  have hc'im : c'.send.iss.val < c'.send.max.val := by
    rw [hsend', iss2, max2]; exact Nat.lt_of_lt_of_le hiu H.env.una_le_max
  have hft' : HasFourTuple c'.state := by
    rw [hst']; rcases hst2 with h0 | h0 | h0 | h0 <;> rw [h0] <;> trivial
  -- the receive acknowledges new data
  have hshift := TcpLayerTopDataGeneralEnvTrace.snd_shift_of_slot H.reads
    (by rcases H.st with h0 | h0 | h0 <;> simp [h0]) hlast H.match0 hiu H.env.una_le_max
  have hsnd := TcpLayerTopCloseArriveClosingGoFields.close_go_snd_sync (bufLaw laws) (runsLaw laws)
    (l' := l) (nm' := NM) (m := m) (x := X) (es := []) H.env H.match0 hst3 hrfin (Or.inl hiu)
    hshift hseg H.rst H.syn H.ackf hverd rfl rfl H.go H.run (fun _ h0 => nomatch h0)
  dsimp only [Fld.holds] at hsnd
  have hunaq : (sndState inc.agreed (inc.proto ++ [.received X])).una = UInt32.ofNat ack.val := by
    have h1 := (hsnd hft' hc'im).2.1
    rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc inc X m [],
      show proj ([] : List (Entry Msg)) = [] from rfl, List.append_nil, hc'una] at h1
    exact h1
  exact ⟨hkeep, hunaq, hrng.2, by rw [hshape], by rw [hshape], by rw [hshape], hsend', hagr',
    ColdKeep.of_eq (by rw [hshape]), hc'una⟩

#print axioms adv_tail

/-- **The slow-start window bound of class A**: with `cwnd ≤ ssthresh` the processed row's
window is at most one SMSS above the old one. The receive tail keeps the ACK check's congestion
state (`adv_tail`); the ACK check leaves `CcAck` (`adv_cc_ack_of_no_eceCut`): Reno's
`OpenAck` bounds the growth by one SMSS, CUBIC's `CubicShape` carries the slow-start bound
(`TcpLayerCubic.cubic_new_ack_slow_start_le`). -/
theorem classA_cubic_cw_bound_ss (H : CTX) (hA : ClassA c c2 sg ack)
    (hle : c.congestion.cwnd.val ≤ c.congestion.ssthresh.val) :
    c'.congestion.cwnd.val ≤ c.congestion.cwnd.val + c.congestion.mss.val := by
  obtain ⟨hiu, hnf, hnf2, hncut, hadv⟩ := hA
  have hnsr : c.state ≠ .SynReceived := by
    rcases H.st with h0 | h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1
  have hntw : c.state ≠ .TimeWait := by
    rcases H.st with h0 | h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1
  obtain ⟨hkeep, -⟩ := adv_tail H hiu hadv
  have hno_ent : ¬ TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack := fun h0 => hnf2 h0.1
  rcases (TcpLayerTopDataArriveQuietResidual.adv_cc_ack_of_no_eceCut H.env H.go hnsr hntw hkeep
    H.lift hadv hnf hno_ent hncut).1 with hopen | ⟨-, hshape⟩
  · exact hopen.2.2.1
  · exact hshape.2 hle

/-- **The congestion-avoidance window bound of class A** (`cwnd > ssthresh`, CUBIC) on a
CLOSE-WAIT, CLOSING or LAST-ACK row: the receive tail keeps the ACK check's congestion state
(`adv_tail`), and the ACK check's CUBIC call against the row's CUBIC state
(`RowMatchesInc.cubic_sync`) bounds the new window
(`TcpLayerTopDataArriveQuietResidual.est_adv_cubic_cw_bound`, any state but SYN-RECEIVED and
TIME-WAIT). -/
theorem classA_cubic_ca_bound (H : CTX) (hA : ClassA c c2 sg ack) :
    CubicCaBound c c' inc X m (rttOf c sg.stamps ack tv) := by
  intro hcub hgt hgrow
  obtain ⟨hiu, hnf, hnf2, hncut, hadv⟩ := hA
  have hft : HasFourTuple c.state := by rcases H.st with h0 | h0 | h0 <;> rw [h0] <;> trivial
  have hnsr : c.state ≠ .SynReceived := by
    rcases H.st with h0 | h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1
  have hntw : c.state ≠ .TimeWait := by
    rcases H.st with h0 | h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1
  have hss0 := H.match0.snd_sync hft (Nat.lt_of_lt_of_le hiu H.env.una_le_max)
  have hestL : established inc.agreed inc.proto = true := by
    unfold established
    rw [H.env.peer_syn, hss0.2.2.2.1, decide_eq_true hiu]; rfl
  obtain ⟨hkeep, hunaq, hack_le, -⟩ := adv_tail H hiu hadv
  have hno_ent : ¬ TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack := fun h0 => hnf2 h0.1
  have hnew : acksNew inc.agreed inc.proto X = true := by
    unfold acksNew
    rw [H.env.snd_una, hunaq, ← TcpProtoSpec.SerialEquivalence.lt32_eq]
    simp only [TcpProtoSpec.Before.lt32,
      TcpLayerTopDataProcPos.ofNat32_sub_toNat (Nat.le_of_lt hadv)
        (by have := H.env.flight_le; omega),
      Bool.and_eq_true, decide_eq_true_eq]
    have := H.env.flight_le
    constructor <;> omega
  have hAeq : ((sndState inc.agreed (inc.proto ++ [.received X])).una -
      (sndState inc.agreed inc.proto).una).toNat = ack.val - c.send.una.val := by
    rw [hunaq, H.env.snd_una]
    exact TcpLayerTopDataProcPos.ofNat32_sub_toNat (Nat.le_of_lt hadv)
      (by have := H.env.flight_le; omega)
  obtain ⟨h1, h2⟩ := TcpLayerTopDataArriveQuietResidual.est_adv_cubic_cw_bound (x := X) (m := m)
    (t := (X).t) (optRtt := rttOf c sg.stamps ack tv) (optUrg := none)
    H.match0 H.match0.cubic_sync H.env H.go hft hnsr hntw hkeep H.lift hadv hcub hnf hno_ent hncut
    hestL hnew hAeq hgrow
  exact ⟨h1.imp id (fun hb => hb.2), h2 hgt⟩

#print axioms classA_cubic_ca_bound

/-- **The CUBIC window bound of class A** (`hcw_bound` of
`TcpLayerTopDataArriveQuietResidual.adv_cubic_reaction_ok_core`) on a CLOSING or LAST-ACK row:
slow start by `classA_cubic_cw_bound_ss`, congestion avoidance by `classA_cubic_ca_bound`. -/
theorem classA_cubic_cw_bound (H : CTX) (hA : ClassA c c2 sg ack)
    (hcub : c.settings.algorithm = .Cubic) :
    c.congestion.cwnd.val < c'.congestion.cwnd.val →
      (c'.congestion.cwnd.val ≤ c.congestion.cwnd.val + c.congestion.mss.val ∨
        (c.congestion.ssthresh.val < c.congestion.cwnd.val ∧
          c'.congestion.cwnd.val ≤ (cubicCaBounds inc.agreed
          (entries inc.log ++ Entry.received X m ::
            TcpLayerTopDataGeneralGoAdvCong.headEs (X).t (rttOf c sg.stamps ack tv) none)).2)) ∧
      (c.congestion.ssthresh.val < c.congestion.cwnd.val →
        c'.congestion.cwnd.val ≤ (cubicCaBounds inc.agreed
          (entries inc.log ++ Entry.received X m ::
            TcpLayerTopDataGeneralGoAdvCong.headEs (X).t (rttOf c sg.stamps ack tv) none)).1) := by
  intro hgrow
  by_cases hle : c.congestion.cwnd.val ≤ c.congestion.ssthresh.val
  · exact ⟨Or.inl (classA_cubic_cw_bound_ss H hA hle), fun hgt => absurd hle (by omega)⟩
  · have hgt : c.congestion.ssthresh.val < c.congestion.cwnd.val := by omega
    obtain ⟨h1, h2⟩ := classA_cubic_ca_bound H hA hcub hgt hgrow
    exact ⟨h1.imp id (fun hb => ⟨hgt, hb⟩), fun _ => h2⟩

/-- `AdvReactionOk` of class A: the congestion record the ACK check leaves, no window cut.
Reno: `adv_cc_ack_of_no_eceCut` (any state but SYN-RECEIVED and TIME-WAIT) with
`adv_reaction_ok_open_all`; CUBIC: `adv_cubic_reaction_ok_core` with `classA_cubic_cw_bound`.
The receive tail keeps the ACK check's congestion state (`close_tail_any`). -/
theorem classA_reaction (H : CTX) (hA : ClassA c c2 sg ack) :
    AdvReactionOk (tcpLocalConfigOf config.receive_bytes key) net inc.agreed (entries inc.log) X m
      (rttOf c sg.stamps ack tv) none (some (congOf c')) false := by
  obtain ⟨hiu, hnf, hnf2, hncut, hadv⟩ := hA
  have hRows := H.rows
  have hlast : (cs (slotRecordId at_ c)).getLast? = some inc := by rw [H.cs_nm]; simp
  have hmem : inc ∈ cs (slotRecordId at_ c) := List.mem_of_getLast? hlast
  have hrec : TcpLayerTopRowsInvPlus.RowRecords (runsLaw laws) c inc :=
    H.recs
  obtain ⟨hseg, -, -, -⟩ := TcpLayerTopDataGeneralGo.segRel_of_take H.dec H.seg_of
    (by rw [← H.bts_eq]; exact H.recv) H.rep
  have hft : HasFourTuple c.state := by rcases H.st with h0 | h0 | h0 <;> rw [h0] <;> trivial
  have hnsr : c.state ≠ .SynReceived := by
    rcases H.st with h0 | h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1
  have hntw : c.state ≠ .TimeWait := by
    rcases H.st with h0 | h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1
  have hss0 := H.match0.snd_sync hft (Nat.lt_of_lt_of_le hiu H.env.una_le_max)
  have hestL : established inc.agreed inc.proto = true := by
    unfold established
    rw [H.env.peer_syn, hss0.2.2.2.1, decide_eq_true hiu]; rfl
  obtain ⟨hkeep, hunaq, hack_le, -⟩ := adv_tail H hiu hadv
  have hno_ent : ¬ TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack := fun h0 => hnf2 h0.1
  have hnew : acksNew inc.agreed inc.proto X = true := by
    unfold acksNew
    rw [H.env.snd_una, hunaq, ← TcpProtoSpec.SerialEquivalence.lt32_eq]
    simp only [TcpProtoSpec.Before.lt32,
      TcpLayerTopDataProcPos.ofNat32_sub_toNat (Nat.le_of_lt hadv)
        (by have := H.env.flight_le; omega),
      Bool.and_eq_true, decide_eq_true_eq]
    have := H.env.flight_le
    constructor <;> omega
  -- the RTT witness, the SMSS cap and `honce`
  obtain ⟨-, hrtt⟩ := TcpLayerTopDataGeneralGoRttInputs.open_rtt_inputs (config := config)
    (key := key) hRows H.slot H.match0 H.env hseg H.rst H.syn H.ackf H.net_eq H.dst H.src H.go
    H.lift H.tsval
  have hrb := TcpLayerTopDataArriveQuietInputs.open_go_records_bundle (now := c.now) (bts := bts)
    (arv := arv) (m := m) (sg := sg) H.rel H.reads hRows H.slot (H.st.imp_left fun hcw => by rw [hcw]; trivial) H.cs_nm H.match0
    hrec H.net_eq H.syn
  have hcap := fun optUrg => hrb.smss_cap hestL H.ret (arv.ce && rxInWin c arv.segment && ecnOn c)
    (sampOf c sg.stamps ack tv) (rttOf c sg.stamps ack tv) optUrg []
  have htime : ∀ e ∈ entries inc.log, e.time ≤ c.now.val := by
    have htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ c.now.val := by
      intro ev hev te hte
      have h1 := H.rel.clock_inv.host_time_le ev hev te hte
      have h2 : s.clock.val ≤ (tcpHostForm config.receive_bytes key).clock l now := by
        rw [H.rel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
      rw [H.now_eq]; omega
    exact TcpLayerTopRecoverable.entries_time_le_of_hostReads H.reads htimeH H.match0.in_names inc
      hmem
  obtain ⟨net', hnet', -, htr⟩ := (H.reads.1 _ H.match0.in_names).2.2.2.2.2.2.2.2 inc hmem
  have hsynx : (X).seg.header.flags.syn = false := H.syn
  have hsyn' : (X).seg.isSyn = false := by simpa [Segment.isSyn] using hsynx
  have tsAfter : tsOkNow inc.agreed (inc.proto ++ [.received X]) = tsOkNow inc.agreed inc.proto := by
    unfold tsOkNow handshakeSeen
    rw [TcpLayerTopCloseArriveTwRfc.peerSyn_snoc_tw (Or.inl hsyn'),
      TcpLayerTopCloseArriveTwRfc.peerSyns_snoc_tw (Or.inl hsyn')
        (TcpLayerTopCloseArriveClosingGo.crossingSynAck_false_of_no_syn _ _ hsynx),
      TcpLayerTopDataRfcRx.ourSyns_snoc_received]
  have hports := TcpLayerTopDataGeneralGo.connectionPortsOk_snoc_rx (x := X) H.reads
    H.match0.in_names hmem ⟨H.dst, H.src⟩
  unfold ConnectionPortsOk at hports
  dsimp only at hports
  have honce := TcpLayerTopDataGeneralGoRttInputs.honce_open (x := X) (m := m) H.match0 hrec.1 hft
    htr H.env.ts_now tsAfter H.env.snd_una H.env.snd_nxt H.env.una_le_max
    (by have := H.env.flight_le; omega) hadv hack_le hunaq htime hseg rfl
    (TcpLayerTopDataGeneralGoRttInputs.ts_offset_of_pair hRows H.slot hft (H.match0.pair_eq hft)
      hnet' H.dst H.src)
    (fun y hy => hports y (by rw [List.filterMap_append]; exact List.mem_append_left _ hy) _
      (by
        rw [List.filterMap_append]
        exact List.mem_append_right _
          (List.mem_filterMap.mpr ⟨.received X, List.mem_singleton_self _, rfl⟩)))
    H.tsval
  have hspan : c.send.max.val - c.send.una.val < 4294967296 := by have := H.env.flight_le; omega
  have hcc := TcpLayerTopDataArriveQuietResidual.adv_cc_ack_of_no_eceCut H.env H.go hnsr hntw hkeep
    H.lift hadv hnf hno_ent hncut
  cases halg : c.settings.algorithm with
  | Reno =>
    have hopen := hcc.2 halg
    have hcub : cubicOn (entries inc.log) = false := by
      rw [H.match0.settings_sync.2.1, halg]
    exact TcpLayerTopDataGeneralGoReactInputs.adv_reaction_ok_open_all
      (tcpLocalConfigOf config.receive_bytes key) net (xOf := fun _ => X) H.match0 hft hestL hnf
      (fun _ => hnew) hcub hopen (fun _ optUrg => hcap optUrg) hss0.2.1 hss0.2.2.1 H.env.una_le_max hspan
      (fun _ _ => TcpLayerTopDataGeneralGoReactInputs.adv_reaction_rest_open H.match0 hft hestL hntw
        hcub hopen hss0.2.1 hss0.2.2.1 H.env.una_le_max hspan
        (fun r hr => hrtt bts (arv.ce && rxInWin c arv.segment && ecnOn c) [] r hr) honce)
      [] none
  | Cubic =>
    exact TcpLayerTopDataArriveQuietResidual.adv_cubic_reaction_ok_core H.match0 H.env hft hiu hestL
      halg hnf hcc.1 hnew (hcap none)
      (fun r hr => hrtt bts (arv.ce && rxInWin c arv.segment && ecnOn c) [] r hr)
      (classA_cubic_cw_bound H ⟨hiu, hnf, hnf2, hncut, hadv⟩ halg) honce

/-- `cong_sync` of the processed row, class A. -/
theorem classA_cong (H : CTX) (hA : ClassA c c2 sg ack) :
    Fld.cong_sync.holds (bufLaw laws) (runsLaw laws)
      (logOf l NM inc X m (rttOf c sg.stamps ack tv) (some (congOf c')) false []) NM c'
      (incOf inc X m (rttOf c sg.stamps ack tv) (some (congOf c')) false []) := by
  obtain ⟨hiu, hnf, hnf2, hncut, hadv⟩ := hA
  obtain ⟨hseg, -, -, -⟩ := TcpLayerTopDataGeneralGo.segRel_of_take H.dec H.seg_of
    (by rw [← H.bts_eq]; exact H.recv) H.rep
  have hft : HasFourTuple c.state := by rcases H.st with h0 | h0 | h0 <;> rw [h0] <;> trivial
  have hnsr : c.state ≠ .SynReceived := by
    rcases H.st with h0 | h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1
  have hntw : c.state ≠ .TimeWait := by
    rcases H.st with h0 | h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1
  obtain ⟨hkeep, hunaq, -, hends, hhas, hlastw, hsend, hagr, hcold, -⟩ :=
    adv_tail H hiu hadv
  have heq : incOf inc X m (rttOf c sg.stamps ack tv) (some (congOf c')) false [] =
      procInc inc (Entry.received X m ::
        (TcpLayerTopDataGeneralGoAdvCong.headEs (X).t (rttOf c sg.stamps ack tv) none ++
          [Entry.congestion (X).t (congOf c')])) := by
    simp [incOf, burstEs, TcpLayerTopDataGeneralGoAdvCong.headEs,
      TcpLayerTopDataProcBurst.optEntry, TcpLayerTopDataProcBurst.optCwnd]
  rw [heq]
  by_cases hece : c.agreed.ecn = .On ∧ (X).seg.header.flags.ece = true
  · exact TcpLayerTopDataGeneralGoAdvCongCc.adv_cong_sync_of_ack_view_ece (bufLaw laws)
      (runsLaw laws) H.env H.match0 hseg H.ackf H.go hft hnsr hntw hsend hkeep hends hcold hagr
      hhas hlastw hiu rfl H.lift hadv hunaq hnf hece.1 hece.2 hnf2
  · have hnoece : c.agreed.ecn = .Off ∨ (X).seg.header.flags.ece = false := by
      cases h1 : c.agreed.ecn
      · exact Or.inl rfl
      · cases h2 : (X).seg.header.flags.ece
        · exact Or.inr rfl
        · exact (hece ⟨h1, h2⟩).elim
    exact TcpLayerTopDataGeneralGoAdvCongCc.adv_cong_sync_of_ack_view_cc (bufLaw laws)
      (runsLaw laws) H.env H.match0 hseg H.ackf H.go hft hnsr hntw hsend hkeep hends hcold hagr
      hhas hlastw hiu rfl H.lift hadv hunaq hnf hnoece hnf2

/-- `ecn_sync` of the processed row, class A: `peerFin_adv_ecn_sync` (CLOSING and LAST-ACK, the ACK
of our FIN in CLOSING included), the record `optCwnd (decide (eceCut c sg))` after it. The closing tail's
ECN state is `tailEcnCe c2 sg (rxInWin && ce)` (`close_tail_any`); the RTO bound is the processed
row's `rto_sync` (`close_go_timing_fields`, passed in by `out_of_parts`). With an ECN-Echo cut
(`emitCwndRed = decide (eceCut c sg)`) the connection may mark (`hmay`). -/
theorem adv_ecn_cut (H : CTX) (hiu : c.send.iss.val < c.send.una.val)
    (hadv : c.send.una.val < ack.val)
    (hno_ent : ¬ TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack) (hmay : eceCut c sg → ecnMayMark inc.proto = true)
    (hrto : Fld.rto_sync.holds (bufLaw laws) (runsLaw laws)
      (logOf l NM inc X m (rttOf c sg.stamps ack tv) (some (congOf c')) (decide (eceCut c sg)) []) NM c'
      (incOf inc X m (rttOf c sg.stamps ack tv) (some (congOf c')) (decide (eceCut c sg)) [])) :
    Fld.ecn_sync.holds (bufLaw laws) (runsLaw laws)
      (logOf l NM inc X m (rttOf c sg.stamps ack tv) (some (congOf c')) (decide (eceCut c sg)) []) NM c'
      (incOf inc X m (rttOf c sg.stamps ack tv) (some (congOf c')) (decide (eceCut c sg)) []) := by
  have hrec : TcpLayerTopRowsInvPlus.RowRecords (runsLaw laws) c inc :=
    H.recs
  obtain ⟨hseg, -, -, -⟩ := TcpLayerTopDataGeneralGo.segRel_of_take H.dec H.seg_of
    (by rw [← H.bts_eq]; exact H.recv) H.rep
  have hst3 : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck := H.st
  obtain ⟨-, hst2, hst', -, hrtt', -, -, -, -, -, -, -, -, -, -, htimers, -, hshape, -, hecnS, hece', -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.close_tail_any (bufLaw laws) (runsLaw laws) H.env hst3
      (ctx_recv_fin H) hseg H.rst H.syn H.ackf (ctx_verd H) H.go H.run
  obtain ⟨-, hunaq, -, -, -, -, hsend, hagr, -⟩ := adv_tail H hiu hadv
  -- the reduction marker's facts (clause 11): the row stays out of SYN-SENT, our FIN (if sent)
  -- lies past ISS and below SND.MAX, and the tail keeps the ACK check's cwnd
  have hsynS : c'.state ≠ .SynSent := by
    rw [hst']; rcases hst2 with h0 | h0 | h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1
  have hfinmax : ∀ at' : U64, c.send.fin = conn.Fin.Sent at' → at'.val < c.send.max.val := by
    intro at' hs
    rcases H.st with h0 | h0 | h0
    · exact absurd hs (ctx_cw_fin H h0 at')
    · have := (TcpLayerTopDataGeneralGoTakesText.close_fin_flight H.reads H.rows H.slot H.cs_nm
        H.match0 (Or.inl h0) at' hs).2
      omega
    · have := (TcpLayerTopDataGeneralGoTakesText.close_fin_flight H.reads H.rows H.slot H.cs_nm
        H.match0 (Or.inr (Or.inl h0)) at' hs).2
      omega
  have hkeepC : c'.congestion = c2.congestion := by rw [hshape]
  have hrb := TcpLayerTopDataArriveQuietInputs.open_go_records_bundle (now := c.now) (bts := bts)
    (arv := arv) (m := m) (sg := sg) H.rel H.reads H.rows H.slot (H.st.imp_left fun hcw => by rw [hcw]; trivial) H.cs_nm
    H.match0 hrec H.net_eq H.syn
  -- the closing tail's ECN state is the CE and `<CWR>` steps on the ACK check's
  have hecn' : c'.ecn = TcpLayerTopDataGeneralGoSameAckFields.tailEcnCe c2 sg
      (rxInWin c arv.segment && ce) := by
    have htl : ∃ b, TcpLayerTopDataGeneralGo.tailEcn c2 sg = { c2.ecn with ece_owed := b } := by
      unfold TcpLayerTopDataGeneralGo.tailEcn
      split
      · exact ⟨false, rfl⟩
      · exact ⟨c2.ecn.ece_owed, rfl⟩
    obtain ⟨b, hb2⟩ := htl
    have hb : TcpLayerTopDataGeneralGo.ecnB c2.agreed.ecn = ecnOn c2 := by
      unfold TcpLayerTopDataGeneralGo.ecnB ecnOn
      cases c2.agreed.ecn <;> rfl
    rw [hecnS, hece']
    unfold TcpLayerTopDataGeneralGoSameAckFields.tailEcnCe
    rw [hb, hb2]
    cases h1 : (rxInWin c arv.segment && ce && ecnOn c2)
    · simp only [Bool.false_eq_true, ↓reduceIte]
    · simp only [↓reduceIte]
  -- the CE mark honored: in the window, with ECN on
  have hcex : (X).d.ceHonored = ((rxInWin c arv.segment && ce) && ecnOn c) := by
    show (arv.ce && rxInWin c arv.segment && ecnOn c) = _
    unfold ecnOn
    cases hE : c.agreed.ecn with
    | Off => cases arv.ce <;> cases rxInWin c arv.segment <;> cases ce <;> rfl
    | On =>
      have hce : ce = arv.ce :=
        Bool.eq_iff_iff.mpr ⟨fun h0 => H.ce_arv h0, fun h0 => H.ce_back h0 hE⟩
      rw [hce]
      cases arv.ce <;> cases rxInWin c arv.segment <;> rfl
  have hrt' : c'.state ≠ .TimeWait → c'.timers.retransmit = c2.timers.retransmit := by
    intro hn
    rcases htimers with h0 | h0
    · exact h0.1
    · exact absurd (hst'.trans h0.1) hn
  have hft' : HasFourTuple c'.state := by
    rw [hst']; rcases hst2 with h0 | h0 | h0 | h0 <;> rw [h0] <;> trivial
  have heq : incOf inc X m (rttOf c sg.stamps ack tv) (some (congOf c')) (decide (eceCut c sg)) [] =
      procInc inc (Entry.received X m ::
        (TcpLayerTopDataGeneralGoAdvCong.headEs (X).t (rttOf c sg.stamps ack tv) none ++
          [Entry.congestion (X).t (congOf c')] ++
          TcpLayerTopDataProcBurst.optCwnd (decide (eceCut c sg)) (X).t)) := by
    simp [incOf, burstEs, TcpLayerTopDataGeneralGoAdvCong.headEs,
      TcpLayerTopDataProcBurst.optEntry, TcpLayerTopDataProcBurst.optCwnd]
  rw [heq] at hrto ⊢
  dsimp only [Fld.holds] at hrto
  have hrto' : (rtoAfter tcpEndpointConfig.rto inc.agreed
      (entries (procInc inc (Entry.received X m ::
        (TcpLayerTopDataGeneralGoAdvCong.headEs (X).t (rttOf c sg.stamps ack tv) none ++
          [Entry.congestion (X).t (congOf c')] ++
          TcpLayerTopDataProcBurst.optCwnd (decide (eceCut c sg)) (X).t))).log)).rto ≤
        (c'.rtt.rto.val : Rat) := (hrto hft').1
  rw [TcpLayerTopDataGeneralGoLog.procInc_entries] at hrto'
  exact TcpLayerTopCloseArrivePeerFinResidual.peerFin_adv_ecn_sync (nm' := NM) (x := X) (m := m)
    (ce := rxInWin c arv.segment && ce) (t := (X).t) (optRtt := rttOf c sg.stamps ack tv)
    (optUrg := none) (cv := congOf c') H.env H.match0 (Or.inr (Or.inr (Or.inr (H.st))))
    hseg H.syn H.go (fun hn h2 => hn (hst'.trans h2)) hagr hsend hrtt' hecn' hrt' (Or.inl hiu) rfl
    hcex rfl H.lift hadv hunaq hrb.ecn_off_quiet hmay hrto' hno_ent
    hsynS hrec.2.1.fin_past_iss hfinmax
    (by show c'.congestion.cwnd.val = _; rw [hkeepC])

/-- `adv_ecn_cut` without an ECN-Echo cut (`optCwnd false = []`). -/
theorem adv_ecn (H : CTX) (hiu : c.send.iss.val < c.send.una.val)
    (hadv : c.send.una.val < ack.val)
    (hno_ent : ¬ TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack) (hncut : ¬ eceCut c sg)
    (hrto : Fld.rto_sync.holds (bufLaw laws) (runsLaw laws)
      (logOf l NM inc X m (rttOf c sg.stamps ack tv) (some (congOf c')) false []) NM c'
      (incOf inc X m (rttOf c sg.stamps ack tv) (some (congOf c')) false [])) :
    Fld.ecn_sync.holds (bufLaw laws) (runsLaw laws)
      (logOf l NM inc X m (rttOf c sg.stamps ack tv) (some (congOf c')) false []) NM c'
      (incOf inc X m (rttOf c sg.stamps ack tv) (some (congOf c')) false []) := by
  have hd : decide (eceCut c sg) = false := decide_eq_false hncut
  have h := adv_ecn_cut H hiu hadv hno_ent (fun h0 => absurd h0 hncut) (by rw [hd]; exact hrto)
  rw [hd] at h
  exact h

/-- `ecn_sync` of the processed row, class A (`adv_ecn`). -/
theorem classA_ecn (H : CTX) (hA : ClassA c c2 sg ack)
    (hrto : Fld.rto_sync.holds (bufLaw laws) (runsLaw laws)
      (logOf l NM inc X m (rttOf c sg.stamps ack tv) (some (congOf c')) false []) NM c'
      (incOf inc X m (rttOf c sg.stamps ack tv) (some (congOf c')) false [])) :
    Fld.ecn_sync.holds (bufLaw laws) (runsLaw laws)
      (logOf l NM inc X m (rttOf c sg.stamps ack tv) (some (congOf c')) false []) NM c'
      (incOf inc X m (rttOf c sg.stamps ack tv) (some (congOf c')) false []) :=
  adv_ecn H hA.1 hA.2.2.2.2 (fun h0 => hA.2.2.1 h0.1) hA.2.2.2.1 hrto

theorem classA_out (H : CTX) (hA : ClassA c c2 sg ack) (hretx : RetxArmed c' s'.clock) :
    ∃ optRtt optCong emit rr, OUT optRtt optCong emit rr :=
  ⟨_, _, _, _, out_of_parts H hA.1 hretx _ _ [] (fun _ h => nomatch h) (fun _ h => nomatch h)
    (fun _ => TcpLayerTopCloseArrivePeerFinResidual.burst_single (Or.inr rfl))
    (TcpLayerTopDataGeneralGoReact.reactionStep_nil config.receive_bytes key net inc.agreed
      inc.start.isReopened _) (no_third H hA.1 hA.2.2.1 _ _) (classA_reaction H hA) (classA_cong H hA)
    (classA_ecn H hA)⟩

/-! ### An ACK of nothing new (classes E and F) -/

/-- `AdvReactionOk` of an ACK of nothing new (SEG.ACK ≤ SND.UNA): no RTT sample, no
congestion record, no window cut; nothing is newly acknowledged and nothing is repaired
(`TcpLayerTopCloseArrivePeerFinResidual.peerFin_nonAdv_advReactionOk`, any synchronized
state). -/
theorem nonadv_reaction (H : CTX) (hiu : c.send.iss.val < c.send.una.val)
    (hle : ack.val ≤ c.send.una.val) :
    AdvReactionOk (tcpLocalConfigOf config.receive_bytes key) net inc.agreed (entries inc.log) X m
      (rttOf c sg.stamps ack tv) none none false := by
  have hnadv : ¬ c.send.una.val < ack.val := Nat.not_lt.mpr hle
  have hr : rttOf c sg.stamps ack tv = none := by
    unfold TcpLayerTopDataGeneralGoRttInputs.rttOf; simp [hnadv]
  have hs : sampOf c sg.stamps ack tv = none := by
    unfold TcpLayerTopDataGeneralGoRttInputs.sampOf; simp [hnadv]
  have hx : X = openRx c c.now.val bts arv .process (arv.ce && rxInWin c arv.segment && ecnOn c) []
      none := by
    simp only [xOf, hs]
  obtain ⟨hseg, -, -, -⟩ := TcpLayerTopDataGeneralGo.segRel_of_take H.dec H.seg_of
    (by rw [← H.bts_eq]; exact H.recv) H.rep
  have hft : HasFourTuple c.state := by rcases H.st with h0 | h0 | h0 <;> rw [h0] <;> trivial
  rw [hr, hx]
  exact TcpLayerTopCloseArrivePeerFinResidual.peerFin_nonAdv_advReactionOk (config := config)
    (key := key) (net := net) (m := m) H.match0 H.env hft
    (Nat.lt_of_lt_of_le hiu H.env.una_le_max) hseg H.ackf H.go H.lift hnadv

/-- **The ACK check keeps the recovery state** on an ACK of nothing new (SEG.ACK ≤ SND.UNA) whose
ACK check's row is outside fast recovery: `same_ack_congestion`'s entry split (a first duplicate
would put the row in fast recovery, `close_go_third_fast`). -/
theorem nonadv_recovery_kept (H : CTX) (hiu : c.send.iss.val < c.send.una.val)
    (hle : ack.val ≤ c.send.una.val) (hnf2 : c2.congestion.recovery ≠ .Fast) :
    c2.congestion.recovery = c.congestion.recovery := by
  have hopen : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
      c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck := by
    rcases H.st with h0 | h0 | h0 <;> simp [h0]
  have hlim : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt H.env.una_le_max H.env.max_lim
  have hquiet : ack = c.send.una → sg.text = 0#usize → ((sg.flags &&& arrive.FIN) != 0#u8) = false →
      c.send.una.val < c.send.max.val →
      ¬ TcpLayerTopCloseArriveUnaSpec.DuplicateFirstGuard c sg.window :=
    fun ha ht hf hfl g => hnf2 (close_go_third_fast H hiu H.lift ⟨ha, ht, hf, hfl, g⟩)
  -- the ACK check: the recovery state kept, the round's send count read
  obtain ⟨cg0, c30, hframe0, -, hdupq0, hnodup0, hentry0, -, -, -⟩ :=
    TcpLayerTopDataGeneralGoReactCong.same_ack_congestion
      (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
      (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst) (runsLaw laws) H.env.sacked hlim H.env.cong
      H.env.cold (Nat.le_trans H.env.iss_lo H.env.iss_le_una) (Nat.le_of_lt H.env.max_lim) hopen
      H.go H.lift hle
  obtain ⟨-, f0rec, f0recov, f0dup, -, -, -⟩ := hframe0
  rcases hentry0 with ⟨same, -⟩ | ⟨r3, -, -, entered, -⟩
  · rw [same]
    by_cases hA : ack = c.send.una ∧ sg.text = 0#usize ∧
        ((sg.flags &&& arrive.FIN) != 0#u8) = false ∧ c.send.una.val < c.send.max.val ∧
        c.has_rx_ack_window = true ∧ c.last_rx_ack_window = sg.window
    · have hng : ¬ TcpLayerTopCloseArriveCcSpec.DupFirstGuard cg0 c.send.una := by
        rintro ⟨g1, g2, g3⟩
        exact hquiet hA.1 hA.2.1 hA.2.2.1 hA.2.2.2.1 ⟨hA.2.2.2.2.1, hA.2.2.2.2.2,
          by rw [← f0recov]; exact g1, by rw [← f0dup]; exact g2, by rw [← f0rec]; exact g3⟩
      have e := congrArg congestion.Congestion.recovery (hdupq0 hA.1 hiu hA.2 hng).1
      exact e.trans f0recov
    · have e := congrArg congestion.Congestion.recovery
        (hnodup0 (fun ha _ t => hA ⟨ha, t⟩)).1
      exact e.trans f0recov
  · exact absurd (show c2.congestion.recovery = .Fast from entered.2.2.2.2.1) hnf2

/-- **An ACK of nothing new keeps our FIN's record** (SEG.ACK ≤ SND.UNA): the ACK check leaves
our FIN at or above SND.UNA (`hfin_flight`), so it keeps it (`arrive_ack_with_sync_total_detail_spec`),
and the receive tail keeps the send record (`close_tail_any`). -/
theorem nonadv_fin_kept (H : CTX) (hle : ack.val ≤ c.send.una.val) :
    c'.send.fin = c.send.fin := by
  have hnadv : ¬ c.send.una.val < ack.val := Nat.not_lt.mpr hle
  obtain ⟨hseg, -, -, -⟩ := TcpLayerTopDataGeneralGo.segRel_of_take H.dec H.seg_of
    (by rw [← H.bts_eq]; exact H.recv) H.rep
  have hst3 : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck := H.st
  have hrfin := ctx_recv_fin H
  have hfin_flight : ∀ at' : U64, c.send.fin = .Sent at' →
      c.send.una.val ≤ at'.val ∧ at'.val + 1 = c.send.max.val := by
    rcases H.st with h0 | h0 | h0
    · exact fun at' hs => absurd hs (ctx_cw_fin H h0 at')
    · exact TcpLayerTopDataGeneralGoTakesText.close_fin_flight H.reads H.rows H.slot H.cs_nm
        H.match0 (Or.inl h0)
    · exact TcpLayerTopDataGeneralGoTakesText.close_fin_flight H.reads H.rows H.slot H.cs_nm
        H.match0 (Or.inr (Or.inl h0))
  obtain ⟨-, -, -, -, -, -, -, -, vsend, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.close_tail_any (bufLaw laws) (runsLaw laws) H.env hst3
      hrfin hseg H.rst H.syn H.ackf (ctx_verd H) H.go H.run
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := H.env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack1, step, actual, selected, liftAck, outside, inside, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec
      _ _ _ _ (bufLaw laws) (runsLaw laws) c sg sack sack_len H.env.state H.env.cold
      H.env.send_buf H.env.sacked H.env.iss_lo
      (by have := H.env.iss_le_una; have := H.env.una_le_max; have := H.env.max_lim; omega)
      H.env.iss_le_una H.env.una_le_max (le_of_lt H.env.max_lim)
      (by have := H.env.una_le_max; have := H.env.max_lim; omega) H.env.next_lim H.env.send_shift
      H.env.cong H.env.rtt_valid H.env.rtt_bounded hflight
  rw [H.go] at selected
  obtain ⟨sameStep, sameRow⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj selected)
  subst sameStep sameRow
  rw [H.lift] at liftAck
  obtain rfl := TcpLayerArrive.ok_inj liftAck
  have range : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
    by_contra wrong
    have dropped : arrive.Step.Go = .Drop := (outside (by omega)).1
    cases dropped
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, hfa2⟩ := inside range
  have hfa0 : (match c.send.fin with
      | .Sent at' => decide ((if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val)
      | _ => false) = false := by
    cases hf : c.send.fin with
    | None => rfl
    | Queued => rfl
    | Sent at' =>
      have h1 := (hfin_flight at' hf).1
      simp only [hnadv, ↓reduceIte, decide_eq_false_iff_not]
      omega
  have hfin2 : c2.send.fin = c.send.fin := (hfa2.1 hfa0).2.2.2.2.2.1
  have hfinS : c'.send.fin = c.send.fin := by rw [vsend]; exact hfin2
  exact hfinS

#print axioms nonadv_fin_kept

/-- `ecn_sync` of the processed row after an ACK of nothing new (SEG.ACK ≤ SND.UNA), no
ECN-Echo cut and the ACK check's row outside fast recovery: no reaction after the receive.
The row facts are `TcpLayerTopCloseArriveClosingGoTiming.close_go_same_ack_ecn_row` (no cut,
and no first duplicate: it would put the ACK check's row in fast recovery,
`close_go_third_fast`), the log side
`TcpLayerTopDataGeneralGoSameAckFields.same_ack_ecn_sync_open` with no reaction. -/
theorem nonadv_ecn (H : CTX) (hiu : c.send.iss.val < c.send.una.val)
    (hle : ack.val ≤ c.send.una.val) (hnf2 : c2.congestion.recovery ≠ .Fast)
    (hnc : ¬ eceCut c sg) :
    Fld.ecn_sync.holds (bufLaw laws) (runsLaw laws)
      (logOf l NM inc X m (rttOf c sg.stamps ack tv) none false []) NM c'
      (incOf inc X m (rttOf c sg.stamps ack tv) none false []) := by
  have hnadv : ¬ c.send.una.val < ack.val := Nat.not_lt.mpr hle
  have hr : rttOf c sg.stamps ack tv = none := by
    unfold TcpLayerTopDataGeneralGoRttInputs.rttOf; simp [hnadv]
  rw [hr]
  obtain ⟨hseg, -, -, -⟩ := TcpLayerTopDataGeneralGo.segRel_of_take H.dec H.seg_of
    (by rw [← H.bts_eq]; exact H.recv) H.rep
  have hft : HasFourTuple c.state := by rcases H.st with h0 | h0 | h0 <;> rw [h0] <;> trivial
  have hntw : c.state ≠ .TimeWait := by
    rcases H.st with h0 | h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1
  have hst3 : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck := H.st
  have hcwfin : c.state = .CloseWait → ∀ at' : U64, c.send.fin ≠ .Sent at' := by
    exact ctx_cw_fin H
  have hrfin := ctx_recv_fin H
  have hreads := H.recs.2.1
  have hfin_flight : ∀ at' : U64, c.send.fin = .Sent at' →
      c.send.una.val ≤ at'.val ∧ at'.val + 1 = c.send.max.val := by
    rcases H.st with h0 | h0 | h0
    · exact fun at' hs => absurd hs (ctx_cw_fin H h0 at')
    · exact TcpLayerTopDataGeneralGoTakesText.close_fin_flight H.reads H.rows H.slot H.cs_nm
        H.match0 (Or.inl h0)
    · exact TcpLayerTopDataGeneralGoTakesText.close_fin_flight H.reads H.rows H.slot H.cs_nm
        H.match0 (Or.inr (Or.inl h0))
  have hestL := TcpLayerTopCloseArriveClosingGoTiming.established_of_synAcked H.env H.match0 hft hiu
  -- the row: the ECN state (`close_go_same_ack_ecn_row`)
  obtain ⟨rst, ragr, runa, rmax, rece, -, rkeep, -, -, rhold, -, -, -, -, -, rtimer, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTiming.close_go_same_ack_ecn_row (bufLaw laws) (runsLaw laws)
      H.env hst3 hrfin hcwfin hseg H.rst H.syn H.ackf (ctx_verd H) H.go H.run H.lift hle hfin_flight
  have hfinS : c'.send.fin = c.send.fin := nonadv_fin_kept H hle
  -- the reduction marker's row facts (clause 11): ISS kept, the state kept (not SYN-SENT)
  have hissK : c'.send.iss = c.send.iss :=
    (TcpLayerTopCloseArriveClosingGoFields.close_go_send_any (bufLaw laws) (runsLaw laws) H.env
      hst3 hrfin hseg H.rst H.syn H.ackf (ctx_verd H) H.go H.run).2.2.2.1
  have hsynS : c'.state ≠ .SynSent := by
    rw [rst]; rcases H.st with h0 | h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1
  -- the spec: SND.UNA kept
  have hss0 := H.match0.snd_sync hft (Nat.lt_of_lt_of_le hiu H.env.una_le_max)
  have hiss_some : (sndState inc.agreed inc.proto).iss.isSome = true := by rw [hss0.1]; rfl
  have hnew_f : acksNew inc.agreed inc.proto X = false := by
    rw [TcpLayerTopCloseArrivePeerFinInputs.peerFin_go_acks_new (mem := mem) (laws := laws) H.env
      hiss_some hseg H.ackf H.go H.lift]
    exact decide_eq_false hnadv
  have hun : (sndState inc.agreed (inc.proto ++ [.received X])).una =
      (sndState inc.agreed inc.proto).una := by
    have hlt_f : lt32 (sndState inc.agreed inc.proto).una
        (sndState inc.agreed (inc.proto ++ [.received X])).una = false := hnew_f
    have h1 := (TcpLayerTopCloseArriveFinAckRfc.una_snoc_process inc.agreed inc.proto X rfl H.ackf
      hiss_some).1
    rw [h1] at hlt_f ⊢
    cases hc : (lt32 (sndState inc.agreed inc.proto).una (X).seg.header.ack &&
        le32 (X).seg.header.ack (sndState inc.agreed inc.proto).nxt) with
    | false => rfl
    | true =>
      simp only [hc, ↓reduceIte] at hlt_f
      have hlt_t := (Bool.and_eq_true_iff.mp hc).1
      rw [hlt_t] at hlt_f; cases hlt_f
  -- the ECN-Echo owed: the CE mark the native run takes is the arrival's when ECN is on
  have hb : TcpLayerTopDataGeneralGo.ecnB c.agreed.ecn = ecnOn c := by
    unfold TcpLayerTopDataGeneralGo.ecnB ecnOn; rfl
  have hceq : (rxInWin c arv.segment && ce && ecnOn c) =
      (arv.ce && rxInWin c arv.segment && ecnOn c) := by
    cases hE : c.agreed.ecn with
    | Off => simp [ecnOn, hE]
    | On =>
      have hce : ce = arv.ce :=
        Bool.eq_iff_iff.mpr ⟨fun h0 => H.ce_arv h0, fun h0 => H.ce_back h0 hE⟩
      rw [hce]
      cases arv.ce <;> cases rxInWin c arv.segment <;> rfl
  have hfl : arv.segment.header.flags = TcpProtoSpec.Flags.ofNat sg.flags.val := hseg.flags
  -- no first duplicate: it would put the ACK check's row in fast recovery
  have hnofirst : ¬ (ack = c.send.una ∧ ((sg.flags &&& arrive.FIN) != 0#u8) = false ∧
      TcpLayerTopDataGeneralGoSameAckFields.SameAckFirst c sg) := by
    rintro ⟨ha, hfin0, text, flight, guard, -⟩
    exact hnf2 (close_go_third_fast H hiu H.lift ⟨ha, text, hfin0, flight, guard⟩)
  obtain ⟨kcwr, kru⟩ := rkeep hnc hnofirst (nonadv_recovery_kept H hiu hle hnf2)
  refine TcpLayerTopDataGeneralGoSameAckFields.same_ack_ecn_sync_open (rs := []) (x := X) H.match0
    hft hntw (fun h => by rw [hestL] at h; cases h)
    (fun _ => TcpLayerTopCloseArriveClosingGoTiming.established_snoc_rx inc.agreed inc.proto X
      H.syn hestL)
    rfl H.syn hun rfl (fun _ h => nomatch h) ragr runa rmax hfinS
    (Nat.lt_of_lt_of_le hiu H.env.una_le_max) ?_
    (hreads.ecn_off_quiet hft) (Or.inl ⟨rfl, kcwr, kru⟩) rhold
    (fun _ => Nat.le_of_eq (congrArg UScalar.val (rtimer hnc)).symm) ?_ hissK hsynS
    (fun rs0 t h => by simp at h) ?_
    (fun _ _ => ⟨(fun _ _ h => nomatch h), (fun i _ _ _ h => by simp at h)⟩)
  · rw [rece, hb, hceq, ← hfl]
    try rfl
  · intro _ hece hon hng _
    have hece' : arv.segment.header.flags.ece = true := hece
    have hblk : TcpLayerTopDataGeneralGoSameAckFields.eceBlock c sg = true := by
      unfold TcpLayerTopDataGeneralGoSameAckFields.eceBlock ecnOn
      rw [hon, TcpLayerTopDataGeneralGoSameAckFields.ece_bit, ← hfl]
      simp [hece']
    exact absurd ⟨hblk, hng⟩ hnc
  · intro _ hece hon
    by_contra hng
    have hece' : arv.segment.header.flags.ece = true := hece
    have hblk : TcpLayerTopDataGeneralGoSameAckFields.eceBlock c sg = true := by
      unfold TcpLayerTopDataGeneralGoSameAckFields.eceBlock ecnOn
      rw [hon, TcpLayerTopDataGeneralGoSameAckFields.ece_bit, ← hfl]
      simp [hece']
    exact hnc ⟨hblk, hng⟩

/-- `cong_sync` of the processed row after an ACK of nothing new (SEG.ACK ≤ SND.UNA), both the
row and the ACK check's row outside fast recovery, with the reaction `rq` after the receive:
none with cwnd and ssthresh kept, or one congestion record of the row's values (and
`cwndReduced`) with cwnd and ssthresh at most the old ones (`hqcw`) and no fast retransmit on
the log (`hlatch`). The ACK check keeps the recovery state (a SACK entry or a first duplicate
would put `c2` in fast recovery, `close_go_third_fast`), the round's send
count up to a SACK reset (`TcpLayerTopDataGeneralGoReactCong.same_ack_congestion`, its last
conjunct), the duplicate count by `isDuplicateAck` (`same_ack_dup_iff` without a `<FIN>`; a
`<FIN>` is no duplicate on either side); the receive tail keeps the ACK check's row
(`close_tail_any`). The log side is
`TcpLayerTopDataGeneralGoSameAckCong.same_ack_cong_sync_quiet`. -/
theorem nonadv_cong_rq (H : CTX) (hiu : c.send.iss.val < c.send.una.val)
    (hle : ack.val ≤ c.send.una.val) (hnf : c.congestion.recovery ≠ .Fast)
    (hnf2 : c2.congestion.recovery ≠ .Fast) (rq : List (Entry Msg))
    (hrq : (rq = [] ∧ c'.congestion.cwnd = c.congestion.cwnd ∧
        c'.congestion.ssthresh = c.congestion.ssthresh) ∨
      ∃ t reduced, rq = Entry.congestion t
        ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩ ::
        TcpLayerTopDataProcBurst.optCwnd reduced t)
    (hlatch : rq ≠ [] →
      fastRetransmitRecord inc.agreed (entries inc.log ++ [Entry.received X m]) = true →
      c.congestion.recovery = .Fast)
    (hqcw : c.congestion.recovery ≠ .Fast →
      c'.congestion.cwnd.val ≤ c.congestion.cwnd.val ∧
      c'.congestion.ssthresh.val ≤ c.congestion.ssthresh.val) :
    Fld.cong_sync.holds (bufLaw laws) (runsLaw laws)
      (logOf l NM inc X m (rttOf c sg.stamps ack tv) none false rq) NM c'
      (incOf inc X m (rttOf c sg.stamps ack tv) none false rq) := by
  have hnadv : ¬ c.send.una.val < ack.val := Nat.not_lt.mpr hle
  have hr : rttOf c sg.stamps ack tv = none := by
    unfold TcpLayerTopDataGeneralGoRttInputs.rttOf; simp [hnadv]
  rw [hr]
  obtain ⟨hseg, -, -, -⟩ := TcpLayerTopDataGeneralGo.segRel_of_take H.dec H.seg_of
    (by rw [← H.bts_eq]; exact H.recv) H.rep
  have hft : HasFourTuple c.state := by rcases H.st with h0 | h0 | h0 <;> rw [h0] <;> trivial
  have hntw : c.state ≠ .TimeWait := by
    rcases H.st with h0 | h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1
  have hnss : c.state ≠ .SynSent := by
    rcases H.st with h0 | h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1
  have hst3 : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck := H.st
  have hopen : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
      c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck := by
    rcases H.st with h0 | h0 | h0 <;> simp [h0]
  have hrfin := ctx_recv_fin H
  have hestL := TcpLayerTopCloseArriveClosingGoTiming.established_of_synAcked H.env H.match0 hft hiu
  have hlim : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt H.env.una_le_max H.env.max_lim
  have issMax := Nat.lt_of_lt_of_le hiu H.env.una_le_max
  have hss0 := H.match0.snd_sync hft issMax
  -- the receive tail keeps the ACK check's row
  obtain ⟨-, -, -, -, -, -, -, -, vsend, vagr, -, -, -, -, -, -, -, hshape, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.close_tail_any (bufLaw laws) (runsLaw laws) H.env hst3
      hrfin hseg H.rst H.syn H.ackf (ctx_verd H) H.go H.run
  have vcong : c'.congestion = c2.congestion := by rw [hshape]
  have vcold : c'.send_cold = c2.send_cold := by rw [hshape]
  have vends : c'.ends = c2.ends := by rw [hshape]
  have vhas : c'.has_rx_ack_window = c2.has_rx_ack_window := by rw [hshape]
  have vlast : c'.last_rx_ack_window = c2.last_rx_ack_window := by rw [hshape]
  -- no first duplicate: it would put the ACK check's row in fast recovery
  have hquiet : ack = c.send.una → sg.text = 0#usize → ((sg.flags &&& arrive.FIN) != 0#u8) = false →
      c.send.una.val < c.send.max.val →
      ¬ TcpLayerTopCloseArriveUnaSpec.DuplicateFirstGuard c sg.window :=
    fun ha ht hf hfl g => hnf2 (close_go_third_fast H hiu H.lift ⟨ha, ht, hf, hfl, g⟩)
  -- the ACK check: the recovery state kept, the round's send count read
  obtain ⟨cg0, c30, hframe0, -, hdupq0, hnodup0, hentry0, -, -, quietRound⟩ :=
    TcpLayerTopDataGeneralGoReactCong.same_ack_congestion
      (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
      (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst) (runsLaw laws) H.env.sacked hlim H.env.cong
      H.env.cold (Nat.le_trans H.env.iss_lo H.env.iss_le_una) (Nat.le_of_lt H.env.max_lim) hopen
      H.go H.lift hle
  have hkept : c2.congestion.recovery = c.congestion.recovery :=
    nonadv_recovery_kept H hiu hle hnf2
  -- the ACK check's row: SND.UNA, SND.MAX, the agreement, the ends, the window heard
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := H.env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack1, step, actual, selected, liftAck, outside, inside, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec
      _ _ _ _ (bufLaw laws) (runsLaw laws) c sg sack sack_len H.env.state H.env.cold
      H.env.send_buf H.env.sacked H.env.iss_lo
      (by have := H.env.iss_le_una; have := H.env.una_le_max; have := H.env.max_lim; omega)
      H.env.iss_le_una H.env.una_le_max (le_of_lt H.env.max_lim)
      (by have := H.env.una_le_max; have := H.env.max_lim; omega) H.env.next_lim H.env.send_shift
      H.env.cong H.env.rtt_valid H.env.rtt_bounded hflight
  rw [H.go] at selected
  obtain ⟨sameStep, sameRow⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj selected)
  subst sameStep sameRow
  rw [H.lift] at liftAck
  obtain rfl := TcpLayerArrive.ok_inj liftAck
  have range : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
    by_contra wrong
    have dropped : arrive.Step.Go = .Drop := (outside (by omega)).1
    cases dropped
  obtain ⟨-, -, -, -, -, -, -, -, -, -, una2, max2, -, -, -, -, ends2, agr2,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, has2, last2, -⟩ := inside range
  simp only [hnadv, ↓reduceIte] at una2
  -- the duplicate count and the recovery point (`same_ack_quiet_cong`), round_end and the cold
  -- send fields (`same_ack_round_cold`)
  obtain ⟨cg, hframe, -, hdupq, hnodup, -⟩ :=
    TcpLayerTopDataGeneralGoSameAckCong.same_ack_quiet_cong
      (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
      (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst) (runsLaw laws) H.env.sacked hlim H.env.cong
      H.env.cold (Nat.le_trans H.env.iss_lo H.env.iss_le_una) (Nat.le_of_lt H.env.max_lim) hopen
      H.go H.lift hle hkept
  obtain ⟨fmss, frec, frecov, fdup, -, -, -⟩ := hframe
  obtain ⟨cg', hframe', hround', hq1, hq2⟩ :=
    TcpLayerTopDataGeneralGoSameAckCong.same_ack_round_cold
      (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
      (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst) (runsLaw laws) H.env.sacked hlim H.env.cong
      H.env.cold (Nat.le_trans H.env.iss_lo H.env.iss_le_una) (Nat.le_of_lt H.env.max_lim) hopen
      H.go H.lift hle hkept
  obtain ⟨fmss', frec', frecov', fdup', -, -, -⟩ := hframe'
  -- the arrival's SEG.ACK against SND.UNA on the wire
  have hge : 4294967296 ≤ c.send.una.val := by
    rw [← show seq.CYCLE.val = 4294967296 by unfold seq.CYCLE; rfl]
    exact Nat.le_trans H.env.iss_lo H.env.iss_le_una
  have hlt62 : c.send.una.val < 2 ^ 62 := by
    rw [← show seq.LIMIT.val = 2 ^ 62 by unfold seq.LIMIT; decide]
    exact hlim
  obtain ⟨ack', lifted', value⟩ := TcpLayerAcceptable.ok_of_spec
    (TcpLayerAcceptable.lift_seq_spec c.send.una sg.ack hlt62)
  rw [H.lift] at lifted'
  obtain rfl := TcpLayerArrive.ok_inj lifted'
  have hb32 : sg.ack.val < 4294967296 := sg.ack.hBounds
  have hwire : arv.segment.header.ack = UInt32.ofNat c.send.una.val ↔ ack = c.send.una := by
    have wire : arv.segment.header.ack = UInt32.ofNat c.send.una.val ↔
        sg.ack.val = c.send.una.val % 4294967296 := by
      rw [hseg.ack, TcpLayerArrive.ofNat32_eq, Nat.mod_eq_of_lt hb32]
    rw [wire, ← TcpLayerAcceptable.at_next _ _ hge hb32, ← value]
    exact ⟨UScalar.eq_of_val_eq, congrArg UScalar.val⟩
  -- RFC 5681's duplicate ACK against the native duplicate test
  let duplicateTest := sg.text = 0#usize ∧ ((sg.flags &&& arrive.FIN) != 0#u8) = false ∧
    c.send.una.val < c.send.max.val ∧ c.has_rx_ack_window = true ∧
    c.last_rx_ack_window = sg.window
  have hiff : isDuplicateAck inc.agreed inc.proto X = true ↔ ack = c.send.una ∧ duplicateTest := by
    cases hfinb : arv.segment.header.flags.fin
    · have iss : (sndState inc.agreed inc.proto).iss.isSome = true := by rw [hss0.1]; rfl
      have synced : (sndState inc.agreed inc.proto).synAcked = true := by
        rw [hss0.2.2.2.1]; exact decide_eq_true hiu
      constructor
      · intro dup
        have test := dup
        rw [TcpLayerTopDataProcSnd.isDuplicateAck_open _ _ _ rfl H.ackf iss synced H.syn hfinb]
          at test
        simp only [Bool.and_eq_true, beq_iff_eq] at test
        have hak := test.1.2.trans H.env.snd_una
        have iff := TcpLayerTopDataGeneralGoReactCong.same_ack_dup_iff (bufLaw laws) (runsLaw laws)
          H.env H.match0 hft hseg hiu rfl H.ackf H.syn hfinb hak
        exact ⟨hwire.mp hak, iff.mp dup⟩
      · rintro ⟨positionEq, tests⟩
        exact (TcpLayerTopDataGeneralGoReactCong.same_ack_dup_iff (bufLaw laws) (runsLaw laws)
          H.env H.match0 hft hseg hiu rfl H.ackf H.syn hfinb (hwire.mpr positionEq)).mpr tests
    · have hfin_u8 : ((sg.flags &&& arrive.FIN) != 0#u8) = true := by
        have h1 := TcpLayerArrive.has_fin sg.flags
        rw [TcpLayerTopCloseArriveSpec.arrive_has_spec] at h1
        exact (TcpLayerArrive.ok_inj h1).trans (by rw [← hseg.flags]; exact hfinb)
      rw [TcpLayerTopCloseArrivePeerFinInputs.peerFin_isDuplicateAck_false inc.agreed inc.proto X
        hfinb]
      constructor
      · intro h0; cases h0
      · rintro ⟨-, t⟩
        exact Bool.noConfusion (hfin_u8.symm.trans t.2.1)
  have hrow : c2.congestion.mss = c.congestion.mss ∧
      c2.congestion.recover = c.congestion.recover ∧
      c2.congestion.recovery = c.congestion.recovery ∧
      c2.congestion.duplicate_acks.val =
        (if isDuplicateAck inc.agreed inc.proto X then
          min (2 ^ 64 - 1) (c.congestion.duplicate_acks.val + 1)
        else c.congestion.duplicate_acks.val) := by
    by_cases hA : ack = c.send.una ∧ duplicateTest
    · obtain ⟨positionEq, tests⟩ := hA
      have hng : ¬ TcpLayerTopCloseArriveCcSpec.DupFirstGuard cg c.send.una := by
        rintro ⟨g1, g2, g3⟩
        exact hquiet positionEq tests.1 tests.2.1 tests.2.2.1 ⟨tests.2.2.2.1, tests.2.2.2.2,
          by rw [← frecov]; exact g1, by rw [← fdup]; exact g2, by rw [← frec]; exact g3⟩
      obtain ⟨heq, hd, -, -⟩ := hdupq positionEq hiu tests hng
      rw [ite_eq_left_of_eq_true _ _ (eq_true (hiff.mpr ⟨positionEq, tests⟩))]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [heq, fmss]
      · rw [heq, frec]
      · rw [heq, frecov]
      · rw [hd, fdup]
    · have heq := (hnodup (fun ack0 _ tests => hA ⟨ack0, tests⟩)).1
      rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => hA (hiff.mp h)))]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [heq, fmss]
      · rw [heq, frec]
      · rw [heq, frecov]
      · rw [heq, fdup]
  have cold : c2.congestion.round_end = cg'.round_end ∧
      TcpLayerTopDataGeneralGoSameAckCong.ColdKeep c c2 := by
    by_cases duplicate : ack = c.send.una ∧ sg.text = 0#usize ∧
        ((sg.flags &&& arrive.FIN) != 0#u8) = false ∧ c.send.una.val < c.send.max.val
    · exact hq1 duplicate (fun hhas hlast hg =>
        hquiet duplicate.1 duplicate.2.1 duplicate.2.2.1 duplicate.2.2.2 ⟨hhas, hlast,
          by rw [← frecov']; exact hg.1, by rw [← fdup']; exact hg.2.1,
          by rw [← frec']; exact hg.2.2⟩)
    · exact hq2 duplicate
  have hround : c2.congestion.round_end = c.congestion.round_end ∨
      c2.congestion.round_end = c.send.max := by rw [cold.1]; exact hround'
  -- the round's send count: kept, or reset by the SACK blocks with SACK agreed
  have hagreedOn : c.agreed.sack = conn.Sack.On → sackAgreed inc.proto = true := by
    obtain ⟨hpeerOn, hourOn⟩ := H.match0.agreed_sack_sync hft hnss hntw
    have hsynsNe : ourSyns inc.proto ≠ [] := by
      intro hnil
      have hnone :=
        TcpLayerTopTimersTickRow.sndState_iss_none_of_ourSyns_nil inc.agreed inc.proto hnil
      have hiss1 := hss0.1
      rw [hnone] at hiss1; cases hiss1
    intro on
    unfold sackAgreed
    simp only [Bool.and_eq_true]
    exact ⟨hourOn on hsynsNe, hpeerOn.mp on⟩
  have roundSent : c'.send_cold.ep_seg_sent = c.send_cold.ep_seg_sent ∨
      (c'.send_cold.ep_seg_sent = 0#u64 ∧
        (sackAgreed inc.proto = true ∨ c.send.una = c.send.max)) := by
    rw [vcold]
    rcases quietRound.1 hnf hkept with same | ⟨reset, on⟩
    · exact Or.inl same
    · exact Or.inr ⟨reset, Or.inl (hagreedOn on)⟩
  -- the log: SND.UNA kept
  have hiss_some : (sndState inc.agreed inc.proto).iss.isSome = true := by rw [hss0.1]; rfl
  have hnew : acksNew inc.agreed inc.proto X = false := by
    rw [TcpLayerTopCloseArrivePeerFinInputs.peerFin_go_acks_new (mem := mem) (laws := laws) H.env
      hiss_some hseg H.ackf H.go H.lift]
    exact decide_eq_false hnadv
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := TcpLayerTopDataGeneralGoSameAckCong.ColdKeep.trans cold.2
    (TcpLayerTopDataGeneralGoSameAckCong.ColdKeep.of_eq vcold)
  refine TcpLayerTopDataGeneralGoSameAckCong.same_ack_cong_sync_quiet (ur := []) (rq := rq)
    H.match0 hft hestL rfl H.ackf hnew
    (by rw [vsend, una2]) (by rw [vsend, max2]) (by rw [vagr, agr2]) (by rw [vends, ends2])
    (by rw [vcong]; exact hrow.1) (by rw [vcong]; exact hrow.2.1) (by rw [vcong]; exact hrow.2.2.1)
    (by rw [vcong]; exact hrow.2.2.2) (by rw [vcong]; exact hround)
    ⟨k1, k2, k3, k4, k5, k6⟩ roundSent (by rw [vhas, has2]) ?_ (Or.inl rfl) hrq hlatch hqcw hntw
  rw [vlast, last2]
  change sg.window.val = arv.segment.header.window.toNat
  rw [hseg.window, UInt16.toNat_ofNat']
  have hb : sg.window.val < 65536 := sg.window.hBounds
  exact (Nat.mod_eq_of_lt hb).symm

/-- `nonadv_cong_rq` with no reaction: outside fast recovery without an ECN-Echo cut the ACK
check keeps cwnd and ssthresh (`same_ack_no_eceCut_not_fast_cong_eq`). -/
theorem nonadv_cong (H : CTX) (hiu : c.send.iss.val < c.send.una.val)
    (hle : ack.val ≤ c.send.una.val) (hnf : c.congestion.recovery ≠ .Fast)
    (hnf2 : c2.congestion.recovery ≠ .Fast) (hnc : ¬ eceCut c sg) :
    Fld.cong_sync.holds (bufLaw laws) (runsLaw laws)
      (logOf l NM inc X m (rttOf c sg.stamps ack tv) none false []) NM c'
      (incOf inc X m (rttOf c sg.stamps ack tv) none false []) := by
  obtain ⟨hseg, -, -, -⟩ := TcpLayerTopDataGeneralGo.segRel_of_take H.dec H.seg_of
    (by rw [← H.bts_eq]; exact H.recv) H.rep
  have hst3 : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck := H.st
  have hopen : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
      c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck := by
    rcases H.st with h0 | h0 | h0 <;> simp [h0]
  have hlim : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt H.env.una_le_max H.env.max_lim
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hshape, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.close_tail_any (bufLaw laws) (runsLaw laws) H.env hst3
      (ctx_recv_fin H) hseg H.rst H.syn H.ackf (ctx_verd H) H.go H.run
  have vcong : c'.congestion = c2.congestion := by rw [hshape]
  have hquiet : ack = c.send.una → sg.text = 0#usize → ((sg.flags &&& arrive.FIN) != 0#u8) = false →
      c.send.una.val < c.send.max.val →
      ¬ TcpLayerTopCloseArriveUnaSpec.DuplicateFirstGuard c sg.window :=
    fun ha ht hf hfl g => hnf2 (close_go_third_fast H hiu H.lift ⟨ha, ht, hf, hfl, g⟩)
  obtain ⟨hcw2, hss2⟩ :=
    TcpLayerTopDataArriveQuietResidual.same_ack_no_eceCut_not_fast_cong_eq (runsLaw laws)
      H.env.sacked hlim H.env.cong hopen H.go H.lift hle hnc
      (fun ha hf0 first => hquiet ha first.1 hf0 first.2.1 first.2.2.1)
      (nonadv_recovery_kept H hiu hle hnf2) hnf
  exact nonadv_cong_rq H hiu hle hnf hnf2 []
    (Or.inl ⟨rfl, by rw [vcong]; exact hcw2, by rw [vcong]; exact hss2⟩) (fun h => absurd rfl h)
    (fun _ => ⟨Nat.le_of_eq (by rw [vcong, hcw2]), Nat.le_of_eq (by rw [vcong, hss2])⟩)

/-! ### Class E: SEG.ACK = SND.UNA, no SACK entry, no ECN-Echo cut -/

/-- `AdvReactionOk` of class E: no congestion record, no window cut. -/
theorem classE_reaction (H : CTX) (hE : ClassE c c2 sg ack) :
    AdvReactionOk (tcpLocalConfigOf config.receive_bytes key) net inc.agreed (entries inc.log) X m
      (rttOf c sg.stamps ack tv) none none false :=
  nonadv_reaction H hE.1 (Nat.le_of_eq hE.2.2.2.2)

/-- `cong_sync` of the processed row, class E. -/
theorem classE_cong (H : CTX) (hE : ClassE c c2 sg ack) :
    Fld.cong_sync.holds (bufLaw laws) (runsLaw laws)
      (logOf l NM inc X m (rttOf c sg.stamps ack tv) none false []) NM c'
      (incOf inc X m (rttOf c sg.stamps ack tv) none false []) :=
  nonadv_cong H hE.1 (Nat.le_of_eq hE.2.2.2.2) hE.2.1 hE.2.2.1 hE.2.2.2.1

/-- `ecn_sync` of the processed row, class E. -/
theorem classE_ecn (H : CTX) (hE : ClassE c c2 sg ack) :
    Fld.ecn_sync.holds (bufLaw laws) (runsLaw laws)
      (logOf l NM inc X m (rttOf c sg.stamps ack tv) none false []) NM c'
      (incOf inc X m (rttOf c sg.stamps ack tv) none false []) :=
  nonadv_ecn H hE.1 (Nat.le_of_eq hE.2.2.2.2) hE.2.2.1 hE.2.2.2.1

theorem classE_out (H : CTX) (hE : ClassE c c2 sg ack) (hretx : RetxArmed c' s'.clock) :
    ∃ optRtt optCong emit rr, OUT optRtt optCong emit rr :=
  ⟨_, _, _, _, out_of_parts H hE.1 hretx _ _ [] (fun _ h => nomatch h) (fun _ h => nomatch h)
    (fun _ => TcpLayerTopCloseArrivePeerFinResidual.burst_single (Or.inr rfl))
    (TcpLayerTopDataGeneralGoReact.reactionStep_nil config.receive_bytes key net inc.agreed
      inc.start.isReopened _) (no_third H hE.1 hE.2.2.1 _ _) (classE_reaction H hE) (classE_cong H hE)
    (fun _ => classE_ecn H hE)⟩

/-! ### Class F: SEG.ACK < SND.UNA, no SACK entry, no ECN-Echo cut -/

/-- `AdvReactionOk` of class F: no congestion record, no window cut. -/
theorem classF_reaction (H : CTX) (hF : ClassF c c2 sg ack) :
    AdvReactionOk (tcpLocalConfigOf config.receive_bytes key) net inc.agreed (entries inc.log) X m
      (rttOf c sg.stamps ack tv) none none false :=
  nonadv_reaction H hF.1 (Nat.le_of_lt hF.2.2.2.2)

/-- `cong_sync` of the processed row, class F. -/
theorem classF_cong (H : CTX) (hF : ClassF c c2 sg ack) :
    Fld.cong_sync.holds (bufLaw laws) (runsLaw laws)
      (logOf l NM inc X m (rttOf c sg.stamps ack tv) none false []) NM c'
      (incOf inc X m (rttOf c sg.stamps ack tv) none false []) :=
  nonadv_cong H hF.1 (Nat.le_of_lt hF.2.2.2.2) hF.2.1 hF.2.2.1 hF.2.2.2.1

/-- `ecn_sync` of the processed row, class F. -/
theorem classF_ecn (H : CTX) (hF : ClassF c c2 sg ack) :
    Fld.ecn_sync.holds (bufLaw laws) (runsLaw laws)
      (logOf l NM inc X m (rttOf c sg.stamps ack tv) none false []) NM c'
      (incOf inc X m (rttOf c sg.stamps ack tv) none false []) :=
  nonadv_ecn H hF.1 (Nat.le_of_lt hF.2.2.2.2) hF.2.2.1 hF.2.2.2.1

theorem classF_out (H : CTX) (hF : ClassF c c2 sg ack) (hretx : RetxArmed c' s'.clock) :
    ∃ optRtt optCong emit rr, OUT optRtt optCong emit rr :=
  ⟨_, _, _, _, out_of_parts H hF.1 hretx _ _ [] (fun _ h => nomatch h) (fun _ h => nomatch h)
    (fun _ => TcpLayerTopCloseArrivePeerFinResidual.burst_single (Or.inr rfl))
    (TcpLayerTopDataGeneralGoReact.reactionStep_nil config.receive_bytes key net inc.agreed
      inc.start.isReopened _) (no_third H hF.1 hF.2.2.1 _ _) (classF_reaction H hF) (classF_cong H hF)
    (fun _ => classF_ecn H hF)⟩


/-! ### Class B: in fast recovery -/

/-- `AdvReactionOk` of an advancing ACK in fast recovery that takes no SACK entry: the record of
the row the ACK leaves meets `CongestionStepOk`'s loss-episode branch
(`adv_reaction_ok_fast`, any four-tuple state but SYN-SENT and TIME-WAIT), from the ACK check's
partial or full ACK (`adv_fast_congestion`; a partial ACK is below SND.MAX, so the native octet
count is `ack - SND.UNA`, `ackedText_eq_before_max`), as `est_adv_fast_reaction_ok`. The receive
tail keeps the ACK check's congestion state (`adv_tail`). -/
theorem classB_adv_reaction (H : CTX) (hiu : c.send.iss.val < c.send.una.val)
    (hf : c.congestion.recovery = .Fast) (hadv : c.send.una.val < ack.val)
    (hno_ent : ¬ TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack) :
    AdvReactionOk (tcpLocalConfigOf config.receive_bytes key) net inc.agreed (entries inc.log) X m
      (rttOf c sg.stamps ack tv) none (some (congOf c')) false := by
  have hRows := H.rows
  have hlast : (cs (slotRecordId at_ c)).getLast? = some inc := by rw [H.cs_nm]; simp
  have hmem : inc ∈ cs (slotRecordId at_ c) := List.mem_of_getLast? hlast
  have hrec : TcpLayerTopRowsInvPlus.RowRecords (runsLaw laws) c inc :=
    H.recs
  obtain ⟨hseg, -, -, -⟩ := TcpLayerTopDataGeneralGo.segRel_of_take H.dec H.seg_of
    (by rw [← H.bts_eq]; exact H.recv) H.rep
  have hft : HasFourTuple c.state := by rcases H.st with h0 | h0 | h0 <;> rw [h0] <;> trivial
  have hnsr : c.state ≠ .SynReceived := by
    rcases H.st with h0 | h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1
  have hntw : c.state ≠ .TimeWait := by
    rcases H.st with h0 | h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1
  have hss0 := H.match0.snd_sync hft (Nat.lt_of_lt_of_le hiu H.env.una_le_max)
  have hestL : established inc.agreed inc.proto = true := by
    unfold established
    rw [H.env.peer_syn, hss0.2.2.2.1, decide_eq_true hiu]; rfl
  obtain ⟨hkeep, hunaq, hack_le, -⟩ := adv_tail H hiu hadv
  have hnew : acksNew inc.agreed inc.proto X = true := by
    unfold acksNew
    rw [H.env.snd_una, hunaq, ← TcpProtoSpec.SerialEquivalence.lt32_eq]
    simp only [TcpProtoSpec.Before.lt32,
      TcpLayerTopDataProcPos.ofNat32_sub_toNat (Nat.le_of_lt hadv)
        (by have := H.env.flight_le; omega),
      Bool.and_eq_true, decide_eq_true_eq]
    have := H.env.flight_le
    constructor <;> omega
  -- the RTT witness, the SMSS cap and `honce`
  obtain ⟨-, hrtt⟩ := TcpLayerTopDataGeneralGoRttInputs.open_rtt_inputs (config := config)
    (key := key) hRows H.slot H.match0 H.env hseg H.rst H.syn H.ackf H.net_eq H.dst H.src H.go
    H.lift H.tsval
  have hrb := TcpLayerTopDataArriveQuietInputs.open_go_records_bundle (now := c.now) (bts := bts)
    (arv := arv) (m := m) (sg := sg) H.rel H.reads hRows H.slot (H.st.imp_left fun hcw => by rw [hcw]; trivial) H.cs_nm H.match0
    hrec H.net_eq H.syn
  have hcap := fun optUrg => hrb.smss_cap hestL H.ret (arv.ce && rxInWin c arv.segment && ecnOn c)
    (sampOf c sg.stamps ack tv) (rttOf c sg.stamps ack tv) optUrg []
  have htime : ∀ e ∈ entries inc.log, e.time ≤ c.now.val := by
    have htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ c.now.val := by
      intro ev hev te hte
      have h1 := H.rel.clock_inv.host_time_le ev hev te hte
      have h2 : s.clock.val ≤ (tcpHostForm config.receive_bytes key).clock l now := by
        rw [H.rel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
      rw [H.now_eq]; omega
    exact TcpLayerTopRecoverable.entries_time_le_of_hostReads H.reads htimeH H.match0.in_names inc
      hmem
  obtain ⟨net', hnet', -, htr⟩ := (H.reads.1 _ H.match0.in_names).2.2.2.2.2.2.2.2 inc hmem
  have hsynx : (X).seg.header.flags.syn = false := H.syn
  have hsyn' : (X).seg.isSyn = false := by simpa [Segment.isSyn] using hsynx
  have tsAfter : tsOkNow inc.agreed (inc.proto ++ [.received X]) = tsOkNow inc.agreed inc.proto := by
    unfold tsOkNow handshakeSeen
    rw [TcpLayerTopCloseArriveTwRfc.peerSyn_snoc_tw (Or.inl hsyn'),
      TcpLayerTopCloseArriveTwRfc.peerSyns_snoc_tw (Or.inl hsyn')
        (TcpLayerTopCloseArriveClosingGo.crossingSynAck_false_of_no_syn _ _ hsynx),
      TcpLayerTopDataRfcRx.ourSyns_snoc_received]
  have hports := TcpLayerTopDataGeneralGo.connectionPortsOk_snoc_rx (x := X) H.reads
    H.match0.in_names hmem ⟨H.dst, H.src⟩
  unfold ConnectionPortsOk at hports
  dsimp only at hports
  have honce := TcpLayerTopDataGeneralGoRttInputs.honce_open (x := X) (m := m) H.match0 hrec.1 hft
    htr H.env.ts_now tsAfter H.env.snd_una H.env.snd_nxt H.env.una_le_max
    (by have := H.env.flight_le; omega) hadv hack_le hunaq htime hseg rfl
    (TcpLayerTopDataGeneralGoRttInputs.ts_offset_of_pair hRows H.slot hft (H.match0.pair_eq hft)
      hnet' H.dst H.src)
    (fun y hy => hports y (by rw [List.filterMap_append]; exact List.mem_append_left _ hy) _
      (by
        rw [List.filterMap_append]
        exact List.mem_append_right _
          (List.mem_filterMap.mpr ⟨.received X, List.mem_singleton_self _, rfl⟩)))
    H.tsval
  have hnss : c.state ≠ .SynSent := by
    rcases H.st with h0 | h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hfinPos, -⟩ :=
    (hRows.slot_wf at_ c H.slot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
  have hsaved : c.send_cold.loss_flight.val ≤ 1073741821 :=
    TcpLayerTopTimersTickRtoOk.saved_flight_from_log H.match0
      ((H.reads.1 (slotRecordId at_ c) H.match0.in_names).2.2.2.2.2.2.2.2 inc hmem) hft hestL hf
  have hlim : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt H.env.una_le_max H.env.max_lim
  have hLv : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; rfl
  have hsum : ack.val + max c.send_cold.loss_flight.val 1 < 2 ^ 64 := by
    have := H.env.max_lim
    have : max c.send_cold.loss_flight.val 1 ≤ 1073741821 := by omega
    omega
  have hquiet : c2.congestion.recovery = .Fast → ack.val ≤ c.congestion.recover.val := by
    intro hF2
    by_contra hgt
    exact hno_ent ⟨hF2, fun h0 => hgt h0.2⟩
  obtain ⟨part, full, -⟩ := TcpLayerTopDataGeneralGoAdvCongCc.adv_fast_congestion
    (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
    (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst) (runsLaw laws) H.env.sacked hlim H.env.cong
    hnsr hntw hiu H.go H.lift hadv hack_le hf H.env.cold hsum hquiet
  -- `recover` is below SND.MAX, so a partial ACK is too
  have hrecmax : c.congestion.recover.val + 1 ≤ c.send.max.val := by
    obtain ⟨-, -, -, -, -, o6, o7, o8, -⟩ := H.match0.cong_sync hft hestL
    have hepS : (lossEpisode inc.agreed (entries inc.log)).1.isSome = true := by
      rcases o6.mp hf with h0 | h0
      · exact o7 h0
      · exact h0
    obtain ⟨ep, hep⟩ := Option.isSome_iff_exists.mp hepS
    exact (o8 ep hep).2.2.2.1
  have hmaxFar : c.send.max.val ≤ seq.FAR.val := by
    have := H.env.max_lim
    have hF : seq.FAR.val = 18446744073709551615 := by unfold seq.FAR; rfl
    omega
  have hms : c'.congestion.mss = c.congestion.mss := by
    rw [hkeep]
    by_cases hp : ack.val ≤ c.congestion.recover.val
    · exact (part hp).2.2.1
    · exact (full (by omega)).2.2.1
  have hssle : c'.congestion.ssthresh.val ≤ c.congestion.ssthresh.val := by
    rw [hkeep]
    by_cases hp : ack.val ≤ c.congestion.recover.val
    · exact (part hp).2.2.2.2.2.1
    · exact (full (by omega)).2.2.2.2.2.2.1
  have hfull : c.congestion.recover.val < ack.val → c'.congestion.cwnd = c'.congestion.ssthresh := by
    intro hgt
    rw [hkeep]
    exact (full hgt).2.2.2.2.2.1
  have hpart : ack.val ≤ c.congestion.recover.val →
      c'.congestion.cwnd.val ≤ c.congestion.cwnd.val + c.congestion.mss.val ∧
      (c.congestion.repair = .Partial →
        c'.congestion.cwnd.val ≤ c.congestion.cwnd.val - (ack.val - c.send.una.val) +
          (if c.congestion.mss.val ≤ ack.val - c.send.una.val then c.congestion.mss.val else 0)) := by
    intro hp
    have pa := part hp
    have hcount : min ack.val (TcpLayerTopDataGeneralGoAckBuf.finAt c) - textStart c =
        ack.val - c.send.una.val :=
      TcpLayerTopDataGeneralGoAckBuf.ackedText_eq_before_max hiu hadv (by omega) hmaxFar
        (hRows.send_max_le_buf at_ c H.slot hft) hfinPos
    rw [hcount] at pa
    rw [hkeep]
    exact ⟨pa.2.2.2.2.2.2.2.2.1, pa.2.2.2.2.2.2.2.2.2.1⟩
  exact TcpLayerTopDataGeneralGoAdvCongCc.adv_reaction_ok_fast
    (tcpLocalConfigOf config.receive_bytes key) net H.match0 hft hnss hntw hestL hf hnew
    (hcap none) hss0.2.1 hss0.2.2.1 H.env.una_le_max (by have := H.env.flight_le; omega) hunaq hadv
    hack_le hms hssle hfull hpart
    (fun r hr => hrtt bts (arv.ce && rxInWin c arv.segment && ecnOn c) [] r hr) honce

/-- `cong_sync` of the processed row on an advancing ACK in fast recovery that takes no SACK
entry: `adv_cong_sync_of_ack_view_fast` (a partial ACK keeps fast recovery, a full one ends it)
with the fields the closing receive tail keeps (`adv_tail`, `close_tail_any`) and the saved loss
flight's bound read from the log (`saved_flight_from_log`). -/
theorem classB_adv_cong (H : CTX) (hiu : c.send.iss.val < c.send.una.val)
    (hf : c.congestion.recovery = .Fast) (hadv : c.send.una.val < ack.val)
    (hno_ent : ¬ TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack) :
    Fld.cong_sync.holds (bufLaw laws) (runsLaw laws)
      (logOf l NM inc X m (rttOf c sg.stamps ack tv) (some (congOf c')) false []) NM c'
      (incOf inc X m (rttOf c sg.stamps ack tv) (some (congOf c')) false []) := by
  have hlast : (cs (slotRecordId at_ c)).getLast? = some inc := by rw [H.cs_nm]; simp
  have hmem : inc ∈ cs (slotRecordId at_ c) := List.mem_of_getLast? hlast
  obtain ⟨hseg, -, -, -⟩ := TcpLayerTopDataGeneralGo.segRel_of_take H.dec H.seg_of
    (by rw [← H.bts_eq]; exact H.recv) H.rep
  have hft : HasFourTuple c.state := by rcases H.st with h0 | h0 | h0 <;> rw [h0] <;> trivial
  have hnsr : c.state ≠ .SynReceived := by
    rcases H.st with h0 | h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1
  have hntw : c.state ≠ .TimeWait := by
    rcases H.st with h0 | h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1
  have hss0 := H.match0.snd_sync hft (Nat.lt_of_lt_of_le hiu H.env.una_le_max)
  have hestL : established inc.agreed inc.proto = true := by
    unfold established
    rw [H.env.peer_syn, hss0.2.2.2.1, decide_eq_true hiu]; rfl
  obtain ⟨hkeep, hunaq, -, hends, hhas, hlastw, hsend, hagr, -⟩ := adv_tail H hiu hadv
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hshape, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.close_tail_any (bufLaw laws) (runsLaw laws) H.env
      (H.st) (ctx_recv_fin H) hseg H.rst H.syn H.ackf (ctx_verd H) H.go H.run
  have hcold : c'.send_cold = c2.send_cold := by rw [hshape]
  have hvalid : inc.Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig :=
    (H.reads.1 (slotRecordId at_ c) H.match0.in_names).2.2.2.2.2.2.2.2 inc hmem
  have hsaved := TcpLayerTopTimersTickRtoOk.saved_flight_from_log H.match0 hvalid hft hestL hf
  have hquiet : c2.congestion.recovery = .Fast → ack.val ≤ c.congestion.recover.val := by
    intro hF2
    by_contra hgt
    exact hno_ent ⟨hF2, fun h0 => hgt h0.2⟩
  have heq : incOf inc X m (rttOf c sg.stamps ack tv) (some (congOf c')) false [] =
      procInc inc (Entry.received X m ::
        (TcpLayerTopDataGeneralGoAdvCong.headEs (X).t (rttOf c sg.stamps ack tv) none ++
          [Entry.congestion (X).t (congOf c')])) := by
    simp [incOf, burstEs, TcpLayerTopDataGeneralGoAdvCong.headEs,
      TcpLayerTopDataProcBurst.optEntry, TcpLayerTopDataProcBurst.optCwnd]
  rw [heq]
  exact TcpLayerTopDataGeneralGoAdvCongCc.adv_cong_sync_of_ack_view_fast (bufLaw laws)
    (runsLaw laws) H.env H.match0 hseg H.ackf H.go hft hnsr hntw hsend hkeep hends hcold hagr
    hhas hlastw hiu rfl H.lift hadv hunaq hf hquiet hsaved

/-- Class B, an advancing ACK that takes no SACK entry and no ECN-Echo cut: `out_of_parts` with no
reaction after the receive's own (an advancing ACK is no third duplicate). -/
theorem classB_adv_out (H : CTX) (hiu : c.send.iss.val < c.send.una.val) (hretx : RetxArmed c' s'.clock)
    (hf : c.congestion.recovery = .Fast) (hadv : c.send.una.val < ack.val)
    (hno_ent : ¬ TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack) (hncut : ¬ eceCut c sg) :
    ∃ optRtt optCong emit rr, OUT optRtt optCong emit rr :=
  ⟨_, _, _, _, out_of_parts H hiu hretx _ _ [] (fun _ h => nomatch h) (fun _ h => nomatch h)
    (fun _ => TcpLayerTopCloseArrivePeerFinResidual.burst_single (Or.inr rfl))
    (TcpLayerTopDataGeneralGoReact.reactionStep_nil config.receive_bytes key net inc.agreed
      inc.start.isReopened _)
    (fun ack0 hl0 hn _ => by
      rw [H.lift] at hl0
      obtain rfl := TcpLayerArrive.ok_inj hl0
      exact absurd hadv hn)
    (classB_adv_reaction H hiu hf hadv hno_ent) (classB_adv_cong H hiu hf hadv hno_ent)
    (adv_ecn H hiu hadv hno_ent hncut)⟩

/-! ### Class E3: an ACK of nothing new entering fast recovery -/

/-- The wire SEG.ACK of an ACK the ACK check lifts to SND.UNA. -/
theorem ack_wire_una (H : CTX) (hak0 : ack = c.send.una) :
    arv.segment.header.ack = UInt32.ofNat c.send.una.val := by
  obtain ⟨hseg, -, -, -⟩ := TcpLayerTopDataGeneralGo.segRel_of_take H.dec H.seg_of
    (by rw [← H.bts_eq]; exact H.recv) H.rep
  have hge : 4294967296 ≤ c.send.una.val := by
    rw [← show seq.CYCLE.val = 4294967296 by unfold seq.CYCLE; rfl]
    exact Nat.le_trans H.env.iss_lo H.env.iss_le_una
  have hlt : c.send.una.val < 2 ^ 62 := by
    rw [← show seq.LIMIT.val = 2 ^ 62 by unfold seq.LIMIT; decide]
    exact Nat.lt_of_le_of_lt H.env.una_le_max H.env.max_lim
  obtain ⟨ack', lifted', value⟩ := TcpLayerAcceptable.ok_of_spec
    (TcpLayerAcceptable.lift_seq_spec c.send.una sg.ack hlt)
  have hsame : ack' = ack := TcpLayerArrive.ok_inj (lifted'.symm.trans H.lift)
  rw [hsame, hak0] at value
  have hb : sg.ack.val < 4294967296 := u32_val_lt sg.ack
  rw [hseg.ack, TcpLayerArrive.ofNat32_eq, Nat.mod_eq_of_lt hb]
  exact (TcpLayerAcceptable.at_next _ _ hge hb).mp value.symm

#print axioms ack_wire_una

open TcpLayerTopDataGeneralGoReact (lossSuffix) in
/-- **The loss reaction of the third duplicate ACK meets the endpoint rules** (RFC 5681
section 3.2, on a CLOSING or LAST-ACK row): after the receive, the log with
`lossSuffix c c2 now (ecnOn c)` appended still meets the endpoint rules and owes nothing
pending. The duplicate stage of the ACK check (`close_go_stage`: the row `before` after the SACK
and ECE steps, its `AckDuplicateOutcome`) gives the trigger and the record
(`TcpLayerTopDataGeneralGo.go_slice_third_duplicate_loss`); the arrival leaves our FIN
unacknowledged (`state_sync`, SND.UNA kept), so the log is in neither LAST-ACK with our FIN
acknowledged nor TIME-WAIT. As `go_slice_third_duplicate_step` on ESTABLISHED. -/
theorem classE3_third_step (H : CTX) (hE3 : ClassE3 c c2 sg ack) (hT : Third c sg ack) :
    ReactionStep config.receive_bytes key net inc.agreed inc.start.isReopened
      (entries inc.log ++ Entry.received X m ::
        burstEs c.now.val (rttOf c sg.stamps ack tv) none none false)
      (lossSuffix c c2 c.now.val (ecnOn c)) := by
  obtain ⟨hiu, hnf, -, -⟩ := hE3
  have hak := ack_wire_una H hT.1
  obtain ⟨hseg, -, -, -⟩ := TcpLayerTopDataGeneralGo.segRel_of_take H.dec H.seg_of
    (by rw [← H.bts_eq]; exact H.recv) H.rep
  have hfinS : arv.segment.header.flags.fin = false := fin_flag_false hseg hT.2.2.1
  obtain ⟨hak0, ht, hfinB, hfl, hgd⟩ := hT
  have hnadv : ¬ c.send.una.val < ack.val := by rw [hak0]; exact Nat.lt_irrefl _
  have hr : rttOf c sg.stamps ack tv = none := by
    unfold TcpLayerTopDataGeneralGoRttInputs.rttOf; simp [hnadv]
  rw [hr]
  change ReactionStep config.receive_bytes key net inc.agreed inc.start.isReopened
    (entries inc.log ++ Entry.received X m ::
      TcpLayerTopDataProcBurst.optEntry (none : Option Nat)
        (fun n => Entry.report (X).t (.urgent n)))
    (lossSuffix c c2 (X).t (ecnOn c))
  have hft : HasFourTuple c.state := by rcases H.st with h0 | h0 | h0 <;> rw [h0] <;> trivial
  have hst3 : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck := H.st
  have hcwfin : c.state = .CloseWait → ∀ at' : U64, c.send.fin ≠ .Sent at' := by
    exact ctx_cw_fin H
  -- the duplicate stage of the ACK check
  obtain ⟨ack1, r, hl1, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hdup⟩ :=
    TcpLayerTopCloseArriveClosingGoTiming.close_go_stage (bufLaw laws) (runsLaw laws) H.env
      hst3 (ctx_recv_fin H) hcwfin hseg H.rst H.syn H.ackf (ctx_verd H) H.go H.run
  have e1 : ack = ack1 := TcpLayerArrive.ok_inj (H.lift.symm.trans hl1)
  rw [← e1] at hdup
  obtain ⟨before, bu, bm, bi, -, hg, hout, hc2, -, hba, hbs, hframe⟩ := hdup hnadv
  have hdupT : (((((ack = before.send.una) && (sg.text = 0#usize)) &&
      (¬ ((sg.flags &&& arrive.FIN) != 0#u8))) && (before.send.max > before.send.una)) &&
      (before.send.una > before.send.iss)) = true := by
    have hf : before.send.una.val < before.send.max.val := by rw [bu, bm]; exact hfl
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨⟨hak0.trans bu.symm, ht⟩, by simp [hfinB]⟩, hf⟩, ?_⟩
    rw [bi, bu]
    exact hiu
  -- the log
  have hestL : established inc.agreed inc.proto = true :=
    TcpLayerTopCloseArriveClosingGoTiming.established_of_synAcked H.env H.match0 hft hiu
  have hact : (X).d.action = .process := rfl
  have hproj : proj (entries inc.log ++ Entry.received X m ::
      TcpLayerTopDataProcBurst.optEntry (none : Option Nat)
        (fun n => Entry.report (X).t (.urgent n))) = inc.proto ++ [.received X] := by
    rw [show entries inc.log ++ Entry.received X m ::
        TcpLayerTopDataProcBurst.optEntry (none : Option Nat)
          (fun n => Entry.report (X).t (.urgent n)) =
        (entries inc.log ++ [Entry.received X m]) ++
          TcpLayerTopDataProcBurst.optEntry (none : Option Nat)
            (fun n => Entry.report (X).t (.urgent n)) by simp,
      TcpProtoSpec.SendStream.proj_append, TcpLayerTopDataGeneralGoReact.urgent_proj,
      List.append_nil, TcpProtoSpec.SendStream.proj_append]
    rfl
  have hended : ended (inc.proto ++ [.received X]) = false := by
    rw [TcpLayerTopHandshakePreEstRxTrace.ended_snoc_rx, H.match0.not_ended]; simp [hact]
  have hawait : awaitingRstClose (inc.proto ++ [.received X]) = false := by
    rw [TcpLayerTopHandshakePreEstRxTrace.awaitingRstClose_snoc_rx, hact]; rfl
  have habort : pendingAbort inc.agreed (inc.proto ++ [.received X]) = false :=
    TcpLayerTopHandshakePreEstRxTrace.pendingAbort_snoc_rx _ _ _
  -- our FIN stays unacknowledged: SND.UNA is kept
  have hun : (sndState inc.agreed (inc.proto ++ [.received X])).una =
      (sndState inc.agreed inc.proto).una :=
    TcpLayerTopDataGeneralGo.sndState_una_snoc_rx_at_una inc.agreed inc.proto X
      (TcpLayerTopDataGeneralGo.not_lt32_of_eq
        (show (X).seg.header.ack = (sndState inc.agreed inc.proto).una from
          hak.trans H.env.snd_una.symm))
  have hofa0 : ourFinAcked inc.agreed inc.proto = false := by
    have h := (H.match0.state_sync hft).2.2.2
    rcases H.st with h0 | h0 | h0 <;> rw [h0] at h <;> exact h
  have hofa : ourFinAcked inc.agreed (inc.proto ++ [.received X]) = false := by
    unfold ourFinAcked at hofa0 ⊢
    rw [TcpLayerTopCloseArriveRfc.ourFinSeq_snoc_received, hun]
    exact hofa0
  have htw : timeWait inc.agreed (inc.proto ++ [.received X]) = false := by
    unfold timeWait
    rw [hofa]
    simp
  have htime : ∀ e ∈ entries inc.log, e.time ≤ c.now.val := by
    have hlast : (cs (slotRecordId at_ c)).getLast? = some inc := by rw [H.cs_nm]; simp
    have hmem : inc ∈ cs (slotRecordId at_ c) := List.mem_of_getLast? hlast
    have htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ c.now.val := by
      intro ev hev te hte
      have h1 := H.rel.clock_inv.host_time_le ev hev te hte
      have h2 : s.clock.val ≤ (tcpHostForm config.receive_bytes key).clock l now := by
        rw [H.rel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
      rw [H.now_eq]; omega
    exact TcpLayerTopRecoverable.entries_time_le_of_hostReads H.reads htimeH H.match0.in_names inc
      hmem
  have htime' : ∀ y ∈ entries inc.log ++ Entry.received X m ::
      TcpLayerTopDataProcBurst.optEntry (none : Option Nat)
        (fun n => Entry.report (X).t (.urgent n)), y.time ≤ (X).t := by
    intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · exact htime y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact Nat.le_refl _
    · simp [TcpLayerTopDataProcBurst.optEntry] at hy
  have hempty_x : (X).seg.data.isEmpty = true := by
    have h := hseg.text
    rw [ht] at h
    simp only [List.isEmpty_iff]
    exact List.eq_nil_of_length_eq_zero h.symm
  have hwindow : (X).seg.header.window = UInt16.ofNat c.last_rx_ack_window.val := by
    show arv.segment.header.window = _
    rw [hseg.window]
    exact congrArg (fun w : U16 => UInt16.ofNat w.val) hgd.2.1.symm
  -- the old record's recovery facts
  have hrec : TcpLayerTopRowsInvPlus.RowRecords (runsLaw laws) c inc :=
    H.recs
  have hrb := TcpLayerTopDataArriveQuietInputs.open_go_records_bundle (now := c.now) (bts := bts)
    (arv := arv) (m := m) (sg := sg) H.rel H.reads H.rows H.slot (H.st.imp_left fun hcw => by rw [hcw]; trivial) H.cs_nm
    H.match0 hrec H.net_eq H.syn
  have hnewreno := hrb.newreno (Nat.lt_trans hiu hfl)
  obtain ⟨_, -, -, _, hdup_eq, hfast_iff, -⟩ := H.match0.cong_sync hft hestL
  have hno_ep : (lossEpisode inc.agreed (entries inc.log)).1 = none := by
    cases hep : (lossEpisode inc.agreed (entries inc.log)).1 with
    | none => rfl
    | some p =>
      exfalso
      exact hnf (hfast_iff.mpr (Or.inr (by simp [hep])))
  have hdup2v : c.congestion.duplicate_acks.val = 2 := hgd.2.2.2.1
  have hdup_lt3 : dupAcks inc.agreed (entries inc.log) < 3 := by
    have hd := hdup_eq (by omega)
    omega
  have hlimited := hrb.limited hestL hno_ep hdup_lt3
  have hsmssCap : c.congestion.mss.val ≤
      smssCap (tcpLocalConfigOf config.receive_bytes key) net inc.agreed
        (entries inc.log ++ [Entry.received X m]) := by
    simpa [TcpLayerTopDataGeneralGoAdvCong.headEs, TcpLayerTopDataProcBurst.optEntry] using
      hrb.smss_cap hestL H.ret (arv.ce && rxInWin c arv.segment && ecnOn c)
        (sampOf c sg.stamps ack tv) none none []
  have hls : lossSuffix c c2 (X).t (ecnOn c) = lossSuffix c r (X).t (ecnOn c) := by
    unfold lossSuffix; rw [hc2]
  rw [hls]
  intro htr hnp
  exact TcpLayerTopDataGeneralGo.go_slice_third_duplicate_loss config.receive_bytes key net
    (bufLaw laws) (runsLaw laws) (x := X) (seg := sg) (ack := ack) (m := m) (optUrg := none)
    (reduced := ecnOn c) H.env H.match0 hft hestL hact H.ackf H.syn hfinS hempty_x hak hgd.1
    hwindow bu bm hbs hba hframe hdupT (hg.mpr hgd) hout hnewreno hlimited hsmssCap htr hnp
    htime' (by rw [hproj]; exact hended) (by rw [hproj]; exact hawait)
    (by rw [hproj]; exact habort) (by rw [hproj]; exact fun _ => hofa) (by rw [hproj]; exact htw)

#print axioms classE3_third_step

open TcpLayerTopDataGeneralGoReact (lossSuffix) in
/-- **`cong_sync` of the processed row after the third duplicate ACK** (CLOSING or LAST-ACK):
the record's new log ends with `lossSuffix`. The ACK check's walk on the same ACK
(`same_ack_walk`, `duplicate_first_cold`) gives fast recovery at SND.MAX - 1, three duplicate
ACKs, the loss flight, no segment of the episode sent, the round and the previous loss window,
and the episode's budget; the receive tail keeps the ACK check's congestion and cold send state
(`close_tail_any`). The log side is `same_ack_cong_sync_third`. As
`same_ack_cong_sync_slice_third` and `same_ack_third_budget` on ESTABLISHED. -/
theorem classE3_third_cong (H : CTX) (hE3 : ClassE3 c c2 sg ack) (hT : Third c sg ack) :
    Fld.cong_sync.holds (bufLaw laws) (runsLaw laws)
      (logOf l NM inc X m (rttOf c sg.stamps ack tv) none false
        (lossSuffix c c2 c.now.val (ecnOn c))) NM c'
      (incOf inc X m (rttOf c sg.stamps ack tv) none false
        (lossSuffix c c2 c.now.val (ecnOn c))) := by
  obtain ⟨hiu, hnf, -, -⟩ := hE3
  have hak := ack_wire_una H hT.1
  obtain ⟨hseg, -, -, -⟩ := TcpLayerTopDataGeneralGo.segRel_of_take H.dec H.seg_of
    (by rw [← H.bts_eq]; exact H.recv) H.rep
  have hfinS : arv.segment.header.flags.fin = false := fin_flag_false hseg hT.2.2.1
  obtain ⟨hak0, ht, hfinB, hfl, hgd⟩ := hT
  have hnadv : ¬ c.send.una.val < ack.val := by rw [hak0]; exact Nat.lt_irrefl _
  have hr : rttOf c sg.stamps ack tv = none := by
    unfold TcpLayerTopDataGeneralGoRttInputs.rttOf; simp [hnadv]
  rw [hr]
  have hft : HasFourTuple c.state := by rcases H.st with h0 | h0 | h0 <;> rw [h0] <;> trivial
  have hst3 : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck := H.st
  have hopen : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
      c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck := by
    rcases H.st with h0 | h0 | h0 <;> simp [h0]
  have hlim : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt H.env.una_le_max H.env.max_lim
  have hestL : established inc.agreed inc.proto = true :=
    TcpLayerTopCloseArriveClosingGoTiming.established_of_synAcked H.env H.match0 hft hiu
  -- the receive tail keeps the ACK check's row
  obtain ⟨-, -, -, -, -, -, -, -, vsend, vagr, -, -, -, -, -, -, -, hshape, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.close_tail_any (bufLaw laws) (runsLaw laws) H.env hst3
      (ctx_recv_fin H) hseg H.rst H.syn H.ackf (ctx_verd H) H.go H.run
  have vcong : c'.congestion = c2.congestion := by rw [hshape]
  have vends : c'.ends = c2.ends := by rw [hshape]
  have vcold : c'.send_cold = c2.send_cold := by rw [hshape]
  have vhas : c'.has_rx_ack_window = c2.has_rx_ack_window := by rw [hshape]
  have vlast : c'.last_rx_ack_window = c2.last_rx_ack_window := by rw [hshape]
  -- the ACK check's row
  have hlift : seq.lift_seq c.send.una sg.ack = ok c.send.una := by
    have h := H.lift; rw [hak0] at h; exact h
  have flight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := H.env.flight_le
    rcases System.Platform.numBits_eq with width | width <;> rw [width] <;> omega
  obtain ⟨ack', step, actual, selected, liftAck, outside, inside, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec
      _ _ _ _ (bufLaw laws) (runsLaw laws) c sg sack sack_len H.env.state H.env.cold
      H.env.send_buf H.env.sacked H.env.iss_lo
      (by have := H.env.iss_le_una; have := H.env.una_le_max; have := H.env.max_lim; omega)
      H.env.iss_le_una H.env.una_le_max (le_of_lt H.env.max_lim)
      (by have := H.env.una_le_max; have := H.env.max_lim; omega) H.env.next_lim H.env.send_shift
      H.env.cong H.env.rtt_valid H.env.rtt_bounded flight
  rw [H.go] at selected
  obtain ⟨sameStep, sameRow⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj selected)
  subst sameStep sameRow
  rw [hlift] at liftAck
  have hack' : c.send.una = ack' := TcpLayerArrive.ok_inj liftAck
  rw [← hack'] at inside
  have range : c.send.una.val - c.send.max_window.val ≤ c.send.una.val ∧
      c.send.una.val ≤ c.send.max.val := ⟨Nat.sub_le _ _, H.env.una_le_max⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, una2, max2, -, -, -, -, ends2, agr2,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, has2, last2, -⟩ := inside range
  simp only [lt_self_iff_false, ↓reduceIte] at una2
  -- the duplicate stage: fast recovery entered at SND.MAX - 1 with the loss flight
  have hcwfin : c.state = .CloseWait → ∀ at' : U64, c.send.fin ≠ .Sent at' := by
    exact ctx_cw_fin H
  obtain ⟨ack1, r, hl1, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hdup⟩ :=
    TcpLayerTopCloseArriveClosingGoTiming.close_go_stage (bufLaw laws) (runsLaw laws) H.env
      hst3 (ctx_recv_fin H) hcwfin hseg H.rst H.syn H.ackf (ctx_verd H) H.go H.run
  have e1 : ack = ack1 := TcpLayerArrive.ok_inj (H.lift.symm.trans hl1)
  rw [← e1] at hdup
  obtain ⟨before, bu, bm, bi, -, hg, hout, hc2r, hc2rc, -, -, hframeB⟩ := hdup hnadv
  have hdupT : (((((ack = before.send.una) && (sg.text = 0#usize)) &&
      (¬ ((sg.flags &&& arrive.FIN) != 0#u8))) && (before.send.max > before.send.una)) &&
      (before.send.una > before.send.iss)) = true := by
    have hf : before.send.una.val < before.send.max.val := by rw [bu, bm]; exact hfl
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨⟨hak0.trans bu.symm, ht⟩, by simp [hfinB]⟩, hf⟩, ?_⟩
    rw [bi, bu]
    exact hiu
  obtain ⟨-, -, -, hfirst, -⟩ := hout
  obtain ⟨-, -, -, hlf, hrecovery, hrecover, hmssB, -⟩ := hfirst hdupT (hg.mpr hgd)
  -- the walk: three duplicate ACKs, the round, the episode's sends and budget
  obtain ⟨self2, self3, self4, ece, newSack, hframe2, hround2, hcold2, huna2, hmax2, hkeep2, hhas2,
    hlast2, hdupC, -, hentry4, hc2cold, hc2cong⟩ :=
    TcpLayerTopDataGeneralGoSameAckCong.same_ack_walk (runsLaw laws) H.env.sacked hlim H.env.cong
      H.env.cold (Nat.le_trans H.env.iss_lo H.env.iss_le_una) (Nat.le_of_lt H.env.max_lim) hopen
      hiu H.go hlift
  obtain ⟨fmss, frec, frecov, fdup, -, -, -⟩ := hframe2
  obtain ⟨gh, gl, g1, g2, g3⟩ := hgd
  have hguard2 : TcpLayerTopCloseArriveCcSpec.DupFirstGuard self2.congestion self2.send.una := by
    refine ⟨by rw [frecov]; exact g1, by rw [fdup]; exact g2, by rw [frec, huna2]; exact g3⟩
  obtain ⟨d1, d2, d3, d5, d6, d7, d8, -⟩ :=
    TcpLayerTopDataGeneralGoSameAckCong.duplicate_first_cold (by rw [fmss]; exact H.env.cong.1)
      (by rw [hhas2]; exact gh) (by rw [hlast2]; exact gl) hguard2 (hdupC ⟨ht, hfinB, hfl⟩)
  -- the log
  have hack_una : (X).seg.header.ack = (sndState inc.agreed inc.proto).una :=
    hak.trans H.env.snd_una.symm
  have hun := TcpLayerTopDataGeneralGo.sndState_una_snoc_rx_at_una inc.agreed inc.proto X
    (TcpLayerTopDataGeneralGo.not_lt32_of_eq hack_una)
  have hnew : acksNew inc.agreed inc.proto X = false := by
    unfold acksNew; rw [hun, TcpProtoSpec.SendStream.lt32_self]
  have hisdup : isDuplicateAck inc.agreed inc.proto X = true :=
    (TcpLayerTopDataGeneralGoReactCong.same_ack_dup_iff (bufLaw laws) (runsLaw laws) H.env H.match0
      hft hseg hiu rfl H.ackf H.syn hfinS hak).mpr ⟨ht, hfinB, hfl, gh, gl⟩
  have h43 : self4 = self3 := by
    rcases hentry4 with h | ⟨enone, -⟩
    · exact h
    · rw [d7] at enone; cases enone
  subst h43
  have hc'cong : c'.congestion = self4.congestion := vcong.trans hc2cong.1
  have hc'cold : c'.send_cold = self4.send_cold := vcold.trans hc2cold
  have hrec : TcpLayerTopRowsInvPlus.RowRecords (runsLaw laws) c inc :=
    H.recs
  -- the episode's budget against the log's outstanding segments
  have hbudget : c'.send_cold.ep_seg_budget.val ≤
      max (outstandingSegments inc.agreed (entries inc.log ++ [Entry.received X m]) / 2) 1 := by
    refine TcpLayerTopDataArriveQuietResidual.third_budget_of_gt_one (fun hgt => ?_)
    rw [hc'cold] at hgt ⊢
    obtain ⟨hpos, hb⟩ := d8 hgt
    obtain ⟨kiss, kfin, kL⟩ := hkeep2
    rw [kL] at hpos hb
    rw [huna2, hmax2, TcpLayerTopCloseArriveCcSpec.recoverySynLen_congr kiss,
      TcpLayerTopCloseArriveCcSpec.recoveryFinLen_congr kfin] at hb
    have hissSome : (sndState inc.agreed (proj (entries inc.log))).iss.isSome = true := by
      change (sndState inc.agreed inc.proto).iss.isSome = true
      simp only [(TcpLayerTopDataGeneralGoAckSeq.snd_una_nxt H.match0 hft
        (Nat.lt_of_lt_of_le hiu H.env.una_le_max)).1, Option.isSome_some]
    have hcov := TcpLayerTopDataArriveQuietResidual.flight_le_outstandingSegments
      (tr := entries inc.log) (u := c.send.una)
      hrec.1.flight_cover hft ⟨[], (List.append_nil _).symm⟩ hissSome H.env.snd_una H.env.snd_nxt
      le_rfl (by have := H.env.flight_le; omega) H.env.iss_le_una
    rw [TcpLayerTopDataArriveQuietResidual.outstandingSegments_snoc_received_at_una inc.agreed
      (entries inc.log) X m hack_una]
    exact Nat.le_trans hb (TcpProtoSpec.recovery_budget_le_of_segment_coverage hpos hcov)
  have hls : lossSuffix c c2 c.now.val (ecnOn c) = lossSuffix c c' (X).t (ecnOn c) := by
    rw [show (X).t = c.now.val from rfl]
    unfold lossSuffix
    rw [vcong]
  show Fld.cong_sync.holds (bufLaw laws) (runsLaw laws) _ NM c'
    (procInc inc (Entry.received X m :: ([] ++ lossSuffix c c2 c.now.val (ecnOn c))))
  rw [hls]
  have hlog := TcpLayerTopDataGeneralGoSameAckCong.third_dup_log_facts H.match0 hft hestL hnew hisdup
    ⟨g1, g2, g3⟩ (m := m)
  refine TcpLayerTopDataGeneralGoSameAckCong.same_ack_cong_sync_third (ur := [])
    H.env H.match0 hft hestL hiu rfl H.ackf hnew g1 hlog.1
    (by rw [vsend, una2]) (by rw [vsend, max2]) (by rw [vagr, agr2]) (by rw [vends, ends2])
    (by rw [vcong, hc2r, hmssB]; exact hframeB.1) (by rw [vcong, hc2r]; exact hrecovery)
    (by rw [vcong, hc2r, hrecover, bm])
    (TcpLayerTopDataGeneralGoSameAckCong.dup_sync_of_eq (by rw [hc'cong, ← hlog.2]; exact d1))
    (by rw [hc'cong, d2]; exact hround2)
    (by rw [vcold, hc2rc, hlf, bm, bu])
    (by rw [hc'cold]; exact d3)
    (by rw [hc'cold, d5]; exact hcold2.1) (by rw [hc'cold, d6]; exact hcold2.2.1)
    (by rw [vhas, has2]) ?_ hbudget hak (Or.inl rfl)
  show c'.last_rx_ack_window.val = arv.segment.header.window.toNat
  rw [vlast, last2, hseg.window, UInt16.toNat_ofNat']
  have hb : sg.window.val < 65536 := sg.window.hBounds
  exact (Nat.mod_eq_of_lt hb).symm

#print axioms classE3_third_cong
/-- **Class E3 is at SEG.ACK = SND.UNA**: an older ACK reaches neither the duplicate stage nor the
SACK entry, so the ACK check keeps the recovery state (`same_ack_congestion`). -/
theorem classE3_ack_una (H : CTX) (hE3 : ClassE3 c c2 sg ack) : ack = c.send.una := by
  obtain ⟨-, hnf, hf2, hnadv⟩ := hE3
  have hle : ack.val ≤ c.send.una.val := Nat.not_lt.mp hnadv
  have hopen : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
      c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck := by
    rcases H.st with h0 | h0 | h0 <;> simp [h0]
  have hlim : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt H.env.una_le_max H.env.max_lim
  obtain ⟨cg0, c30, hframe0, -, -, hnodup0, hentry0, -⟩ :=
    TcpLayerTopDataGeneralGoReactCong.same_ack_congestion
      (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
      (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst) (runsLaw laws) H.env.sacked hlim H.env.cong
      H.env.cold (Nat.le_trans H.env.iss_lo H.env.iss_le_una) (Nat.le_of_lt H.env.max_lim) hopen
      H.go H.lift hle
  obtain ⟨-, -, f0recov, -, -, -, -⟩ := hframe0
  by_contra hne
  rcases hentry0 with ⟨same, -⟩ | ⟨r3, ha, -⟩
  · have e := congrArg congestion.Congestion.recovery (hnodup0 (fun ha => absurd ha hne)).1
    have hkept : c2.congestion.recovery = c.congestion.recovery := by
      rw [same]; exact e.trans f0recov
    exact hnf (hkept.symm.trans hf2)
  · exact hne ha

#print axioms classE3_ack_una

open TcpLayerTopDataGeneralGoReact (lossSuffix) in
/-- **`ecn_sync` of the processed row after a loss reaction on an ACK of nothing new**
(SEG.ACK = SND.UNA; the third duplicate ACK or a SACK entry): the record's new log ends with
`lossSuffix`, whose `cwndReduced` is recorded exactly when ECN is on. The ACK check's ECN marker is
given (`kon`: with ECN on, CWR owed and `reduced_until` at SND.MAX; `koff`: with it off, both
kept); the other row facts are `close_go_same_ack_ecn_row` (a cut at one segment holds the timer,
which only moves later under a hold); the log side is `same_ack_ecn_sync_open`, the congestion
signal the loss detection (`congestionSignal`). As `same_ack_ecn_sync_loss` on ESTABLISHED. -/
theorem classE3_loss_ecn (H : CTX) (hiu : c.send.iss.val < c.send.una.val)
    (hak0 : ack = c.send.una)
    (kon : c.agreed.ecn = .On → c'.ecn.cwr_owed = true ∧ c'.ecn.reduced_until = c.send.max)
    (koff : c.agreed.ecn = .Off →
      c'.ecn.cwr_owed = c.ecn.cwr_owed ∧ c'.ecn.reduced_until = c.ecn.reduced_until) :
    Fld.ecn_sync.holds (bufLaw laws) (runsLaw laws)
      (logOf l NM inc X m (rttOf c sg.stamps ack tv) none false
        (lossSuffix c c2 c.now.val (ecnOn c))) NM c'
      (incOf inc X m (rttOf c sg.stamps ack tv) none false
        (lossSuffix c c2 c.now.val (ecnOn c))) := by
  have hak := ack_wire_una H hak0
  obtain ⟨hseg, -, -, -⟩ := TcpLayerTopDataGeneralGo.segRel_of_take H.dec H.seg_of
    (by rw [← H.bts_eq]; exact H.recv) H.rep
  have hle : ack.val ≤ c.send.una.val := Nat.le_of_eq (congrArg UScalar.val hak0)
  have hnadv : ¬ c.send.una.val < ack.val := Nat.not_lt.mpr hle
  have hr : rttOf c sg.stamps ack tv = none := by
    unfold TcpLayerTopDataGeneralGoRttInputs.rttOf; simp [hnadv]
  rw [hr]
  show Fld.ecn_sync.holds (bufLaw laws) (runsLaw laws) _ NM c'
    (procInc inc (Entry.received X m :: lossSuffix c c2 c.now.val (ecnOn c)))
  have hft : HasFourTuple c.state := by rcases H.st with h0 | h0 | h0 <;> rw [h0] <;> trivial
  have hntw : c.state ≠ .TimeWait := by
    rcases H.st with h0 | h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1
  have hst3 : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck := H.st
  have hcwfin : c.state = .CloseWait → ∀ at' : U64, c.send.fin ≠ .Sent at' := by
    exact ctx_cw_fin H
  have hrfin := ctx_recv_fin H
  have hreads := H.recs.2.1
  have hfin_flight : ∀ at' : U64, c.send.fin = .Sent at' →
      c.send.una.val ≤ at'.val ∧ at'.val + 1 = c.send.max.val := by
    rcases H.st with h0 | h0 | h0
    · exact fun at' hs => absurd hs (ctx_cw_fin H h0 at')
    · exact TcpLayerTopDataGeneralGoTakesText.close_fin_flight H.reads H.rows H.slot H.cs_nm
        H.match0 (Or.inl h0)
    · exact TcpLayerTopDataGeneralGoTakesText.close_fin_flight H.reads H.rows H.slot H.cs_nm
        H.match0 (Or.inr (Or.inl h0))
  have hestL := TcpLayerTopCloseArriveClosingGoTiming.established_of_synAcked H.env H.match0 hft hiu
  -- the row: the ECN state (`close_go_same_ack_ecn_row`)
  obtain ⟨rst, ragr, runa, rmax, rece, -, -, -, -, rhold, -, rcut1, -, -, rmono, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTiming.close_go_same_ack_ecn_row (bufLaw laws) (runsLaw laws)
      H.env hst3 hrfin hcwfin hseg H.rst H.syn H.ackf (ctx_verd H) H.go H.run H.lift hle hfin_flight
  have hfinS : c'.send.fin = c.send.fin := nonadv_fin_kept H hle
  -- the reduction marker's row facts (clause 11): ISS kept, the state kept (not SYN-SENT), the
  -- data end past ISS (our FIN, if sent, lies at or above SND.UNA, which passes ISS)
  have hissK : c'.send.iss = c.send.iss :=
    (TcpLayerTopCloseArriveClosingGoFields.close_go_send_any (bufLaw laws) (runsLaw laws) H.env
      hst3 hrfin hseg H.rst H.syn H.ackf (ctx_verd H) H.go H.run).2.2.2.1
  have hsynS : c'.state ≠ .SynSent := by
    rw [rst]; rcases H.st with h0 | h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1
  have hdeI : c.send.iss.val + 1 ≤ (TcpLayerTier1.eceDataEnd c.send).val := by
    cases hf : c.send.fin with
    | Sent at' =>
      rw [TcpLayerTier1.eceDataEnd_val_of_sent hf]
      have := hfin_flight at' hf
      omega
    | None | Queued =>
      rw [TcpLayerTier1.eceDataEnd_of_not_sent (fun x hx => by rw [hf] at hx; cases hx)]
      have := H.env.una_le_max
      omega
  -- with ECN on the loss reaction records `cwndReduced`
  have hprojOn : c.agreed.ecn = .On →
      proj (lossSuffix c c2 c.now.val (ecnOn c) : List (Entry Msg)) ≠ [] := by
    intro hon hp
    have hon2 : ecnOn c = true := by unfold ecnOn; simp [hon]
    rw [hon2, show proj (lossSuffix c c2 c.now.val true : List (Entry Msg)) =
      [.cwndReduced c.now.val] from rfl] at hp
    cases hp
  -- the spec: SND.UNA kept
  have hun : (sndState inc.agreed (inc.proto ++ [.received X])).una =
      (sndState inc.agreed inc.proto).una :=
    TcpLayerTopDataGeneralGo.sndState_una_snoc_rx_at_una inc.agreed inc.proto X
      (TcpLayerTopDataGeneralGo.not_lt32_of_eq
        (show (X).seg.header.ack = (sndState inc.agreed inc.proto).una from
          hak.trans H.env.snd_una.symm))
  -- the ECN-Echo owed: the CE mark the native run takes is the arrival's when ECN is on
  have hb : TcpLayerTopDataGeneralGo.ecnB c.agreed.ecn = ecnOn c := by
    unfold TcpLayerTopDataGeneralGo.ecnB ecnOn; rfl
  have hceq : (rxInWin c arv.segment && ce && ecnOn c) =
      (arv.ce && rxInWin c arv.segment && ecnOn c) := by
    cases hE : c.agreed.ecn with
    | Off => simp [ecnOn, hE]
    | On =>
      have hce : ce = arv.ce :=
        Bool.eq_iff_iff.mpr ⟨fun h0 => H.ce_arv h0, fun h0 => H.ce_back h0 hE⟩
      rw [hce]
      cases arv.ce <;> cases rxInWin c arv.segment <;> rfl
  have hfl' : arv.segment.header.flags = TcpProtoSpec.Flags.ofNat sg.flags.val := hseg.flags
  have hsat : (core.num.U64.saturating_add c.now (TcpLayerTopCloseSpec.connRtoU64 c)).val =
      min (c.now.val + c.rtt.rto.val) seq.FAR.val := by
    rw [TcpLayerTopHandshakeConnSpecs.sat_add_u64_val_far,
      TcpLayerTopDataGeneralGo.connRtoU64_val_far]
    by_cases fits : c.rtt.rto.val ≤ seq.FAR.val
    · rw [Nat.min_eq_left fits]
    · rw [Nat.min_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge fits)),
        Nat.min_eq_right (Nat.le_add_left _ _),
        Nat.min_eq_right (Nat.le_trans (Nat.le_of_not_ge fits) (Nat.le_add_left _ _))]
  refine TcpLayerTopDataGeneralGoSameAckFields.same_ack_ecn_sync_open
    (rs := lossSuffix c c2 c.now.val (ecnOn c)) (x := X) H.match0
    hft hntw (fun h => by rw [hestL] at h; cases h)
    (fun _ => TcpLayerTopCloseArriveClosingGoTiming.established_snoc_rx inc.agreed inc.proto X
      H.syn hestL)
    rfl H.syn hun rfl
    (TcpLayerTopDataGeneralGoSameAckReact.urgent_quiet_entries c.now.val none
      (lossSuffix c c2 c.now.val (ecnOn c))
      (TcpLayerTopDataGeneralGoSameAckReact.lossSuffix_quiet c c2 c.now.val (ecnOn c)))
    ragr runa rmax hfinS (Nat.lt_of_lt_of_le hiu H.env.una_le_max) ?_
    (hreads.ecn_off_quiet hft) ?_ rhold rmono ?_ hissK hsynS ?_
    (fun hp _ hon => absurd hp (hprojOn hon)) (fun hp hon => absurd hp (hprojOn hon))
  · rw [rece, hb, hceq, ← hfl']
    try rfl
  · cases hon : ecnOn c
    · left
      have hoff' : c.agreed.ecn = .Off := by
        unfold ecnOn at hon; cases h : c.agreed.ecn <;> simp_all
      obtain ⟨k1, k2⟩ := koff hoff'
      exact ⟨rfl, k1, k2⟩
    · right
      have hon' : c.agreed.ecn = .On := by
        unfold ecnOn at hon; cases h : c.agreed.ecn <;> simp_all
      obtain ⟨k1, k2⟩ := kon hon'
      refine ⟨[Entry.lossDetected c.now.val (UInt32.ofNat c.send.una.val),
        Entry.congestion c.now.val
          ⟨c2.congestion.cwnd.val, c2.congestion.ssthresh.val, c2.congestion.mss.val⟩],
        c.now.val, rfl, k1, Nat.le_of_eq (congrArg UScalar.val k2), ?_⟩
      unfold congestionSignal
      rw [show entries inc.log ++ Entry.received X m ::
          [Entry.lossDetected c.now.val (UInt32.ofNat c.send.una.val),
            Entry.congestion c.now.val
              ⟨c2.congestion.cwnd.val, c2.congestion.ssthresh.val, c2.congestion.mss.val⟩] =
          (entries inc.log ++ [Entry.received X m]) ++
            Entry.lossDetected c.now.val (UInt32.ofNat c.send.una.val) ::
              [Entry.congestion c.now.val
                ⟨c2.congestion.cwnd.val, c2.congestion.ssthresh.val, c2.congestion.mss.val⟩] by simp,
        TcpLayerTopDataProcTail.lastTrigger_append_head_react _ _ _ rfl
          (fun e he => by rw [List.mem_singleton] at he; rw [he]; rfl)]
  · intro _ hece hon hng hcw
    have hece' : arv.segment.header.flags.ece = true := hece
    have hblk : TcpLayerTopDataGeneralGoSameAckFields.eceBlock c sg = true := by
      unfold TcpLayerTopDataGeneralGoSameAckFields.eceBlock ecnOn
      rw [hon, TcpLayerTopDataGeneralGoSameAckFields.ece_bit, ← hfl']
      simp [hece']
    obtain ⟨hh, hrt, -⟩ := rcut1 ⟨hblk, hng⟩ hcw
    refine ⟨hh, ?_⟩
    rw [hsat] at hrt
    exact_mod_cast hrt
  · -- a recorded `cwndReduced` is the fast retransmit's with ECN on: `reduced_until` at SND.MAX
    intro rs0 t h
    refine ⟨hdeI, ?_⟩
    cases hon : ecnOn c
    · rw [hon] at h
      have h0 := congrArg List.getLast? h
      simp [lossSuffix, TcpLayerTopDataProcBurst.optEntry, TcpLayerTopDataProcBurst.optCwnd] at h0
    · have hon' : c.agreed.ecn = .On := by
        unfold ecnOn at hon; cases h : c.agreed.ecn <;> simp_all
      rw [(kon hon').2]
      exact TcpLayerTier1.eceDataEnd_le_max c.send

#print axioms classE3_loss_ecn

open TcpLayerTopDataGeneralGoReact (lossSuffix) in
/-- **`ecn_sync` of the processed row after the third duplicate ACK** (CLOSING or LAST-ACK):
`classE3_loss_ecn` with the fast retransmit's marker (`close_go_same_ack_ecn_row`). -/
theorem classE3_third_ecn (H : CTX) (hE3 : ClassE3 c c2 sg ack) (hT : Third c sg ack) :
    Fld.ecn_sync.holds (bufLaw laws) (runsLaw laws)
      (logOf l NM inc X m (rttOf c sg.stamps ack tv) none false
        (lossSuffix c c2 c.now.val (ecnOn c))) NM c'
      (incOf inc X m (rttOf c sg.stamps ack tv) none false
        (lossSuffix c c2 c.now.val (ecnOn c))) := by
  obtain ⟨hiu, -, -, -⟩ := hE3
  obtain ⟨hak0, ht, hfinB, hfl, hgd⟩ := hT
  obtain ⟨hseg, -, -, -⟩ := TcpLayerTopDataGeneralGo.segRel_of_take H.dec H.seg_of
    (by rw [← H.bts_eq]; exact H.recv) H.rep
  have hle : ack.val ≤ c.send.una.val := Nat.le_of_eq (congrArg UScalar.val hak0)
  have hcwfin : c.state = .CloseWait → ∀ at' : U64, c.send.fin ≠ .Sent at' := ctx_cw_fin H
  have hfin_flight : ∀ at' : U64, c.send.fin = .Sent at' →
      c.send.una.val ≤ at'.val ∧ at'.val + 1 = c.send.max.val := by
    rcases H.st with h0 | h0 | h0
    · exact fun at' hs => absurd hs (ctx_cw_fin H h0 at')
    · exact TcpLayerTopDataGeneralGoTakesText.close_fin_flight H.reads H.rows H.slot H.cs_nm
        H.match0 (Or.inl h0)
    · exact TcpLayerTopDataGeneralGoTakesText.close_fin_flight H.reads H.rows H.slot H.cs_nm
        H.match0 (Or.inr (Or.inl h0))
  obtain ⟨-, -, -, -, -, -, -, ron, roff, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTiming.close_go_same_ack_ecn_row (bufLaw laws) (runsLaw laws)
      H.env H.st (ctx_recv_fin H) hcwfin hseg H.rst H.syn H.ackf (ctx_verd H) H.go H.run H.lift hle
      hfin_flight
  have hfirst : ack = c.send.una ∧ ((sg.flags &&& arrive.FIN) != 0#u8) = false ∧
      TcpLayerTopDataGeneralGoSameAckFields.SameAckFirst c sg :=
    ⟨hak0, hfinB, ht, hfl, hgd, hiu⟩
  exact classE3_loss_ecn H hiu hak0 (ron hfirst) (roff hfirst)

#print axioms classE3_third_ecn

open TcpLayerTopDataGeneralGoReact (lossSuffix) in
/-- **`ecn_sync` of the processed row after a SACK entry on an ACK of nothing new** (no third
duplicate ACK): `classE3_loss_ecn` with the entry's marker (`close_go_same_ack_ecn_row`: with ECN
on, CWR owed and `reduced_until` at SND.MAX, RFC 3168 section 6.1.2; with it off, both kept). -/
theorem classE3_sack_ecn (H : CTX) (hE3 : ClassE3 c c2 sg ack) (hT : ¬ Third c sg ack) :
    Fld.ecn_sync.holds (bufLaw laws) (runsLaw laws)
      (logOf l NM inc X m (rttOf c sg.stamps ack tv) none false
        (lossSuffix c c2 c.now.val (ecnOn c))) NM c'
      (incOf inc X m (rttOf c sg.stamps ack tv) none false
        (lossSuffix c c2 c.now.val (ecnOn c))) := by
  have hak0 := classE3_ack_una H hE3
  obtain ⟨hiu, hnf, hf2, -⟩ := hE3
  obtain ⟨hseg, -, -, -⟩ := TcpLayerTopDataGeneralGo.segRel_of_take H.dec H.seg_of
    (by rw [← H.bts_eq]; exact H.recv) H.rep
  have hle : ack.val ≤ c.send.una.val := Nat.le_of_eq (congrArg UScalar.val hak0)
  have hcwfin : c.state = .CloseWait → ∀ at' : U64, c.send.fin ≠ .Sent at' := ctx_cw_fin H
  have hfin_flight : ∀ at' : U64, c.send.fin = .Sent at' →
      c.send.una.val ≤ at'.val ∧ at'.val + 1 = c.send.max.val := by
    rcases H.st with h0 | h0 | h0
    · exact fun at' hs => absurd hs (ctx_cw_fin H h0 at')
    · exact TcpLayerTopDataGeneralGoTakesText.close_fin_flight H.reads H.rows H.slot H.cs_nm
        H.match0 (Or.inl h0)
    · exact TcpLayerTopDataGeneralGoTakesText.close_fin_flight H.reads H.rows H.slot H.cs_nm
        H.match0 (Or.inr (Or.inl h0))
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, rentry⟩ :=
    TcpLayerTopCloseArriveClosingGoTiming.close_go_same_ack_ecn_row (bufLaw laws) (runsLaw laws)
      H.env H.st (ctx_recv_fin H) hcwfin hseg H.rst H.syn H.ackf (ctx_verd H) H.go H.run H.lift hle
      hfin_flight
  have hnf' : ¬ (ack = c.send.una ∧ ((sg.flags &&& arrive.FIN) != 0#u8) = false ∧
      TcpLayerTopDataGeneralGoSameAckFields.SameAckFirst c sg) :=
    fun ⟨ha, hf, ht, hfl, hg, _⟩ => hT ⟨ha, ht, hf, hfl, hg⟩
  obtain ⟨kon, koff⟩ := rentry (fun h => hnf (h.symm.trans hf2)) hnf'
  exact classE3_loss_ecn H hiu hak0 kon koff

#print axioms classE3_sack_ecn

open TcpLayerTopDataGeneralGoReact (lossSuffix lossSuffix_reaction) in
/-- **Class E3 at a third duplicate ACK**: no RTT sample, no congestion record or window cut in
the receive's own reactions, and the loss reaction `lossSuffix` after them
(`classE3_third_step`), assembled by `out_of_parts` with the reaction of an ACK of nothing new
(`nonadv_reaction`), `classE3_third_cong` and `classE3_third_ecn`. -/
theorem classE3_third_out (H : CTX) (hE3 : ClassE3 c c2 sg ack) (hT : Third c sg ack)
    (hretx : RetxArmed c' s'.clock) :
    ∃ optRtt optCong emit rr, OUT optRtt optCong emit rr :=
  ⟨_, _, _, _, out_of_parts H hE3.1 hretx none false (lossSuffix c c2 c.now.val (ecnOn c))
    (lossSuffix_reaction c c2 c.now.val (ecnOn c)) (lossSuffix_nortt c c2 c.now.val (ecnOn c))
    (fun _ => TcpLayerTopCloseArrivePeerFinResidual.burst_single (Or.inl ⟨rfl, by
      cases ecnOn c <;> exact Nat.le_refl _⟩))
    (classE3_third_step H hE3 hT) (fun _ _ _ _ => ⟨none, ecnOn c, rfl⟩)
    (nonadv_reaction H hE3.1 (Nat.le_of_eq (congrArg UScalar.val hT.1))) (classE3_third_cong H hE3 hT)
    (fun _ => classE3_third_ecn H hE3 hT)⟩

open TcpLayerTopDataGeneralGoReact (lossSuffix) in
/-- **The loss reaction of a SACK entry on an ACK of nothing new meets the endpoint rules**
(RFC 6675 section 5, on a CLOSE-WAIT, CLOSING or LAST-ACK row, no third duplicate ACK):
`TcpLayerTopDataGeneralGoReactCong.same_ack_sack_entry_step` with the record's recovery facts
(`RowRecovery.rtoStrict`, `RowRecovery.newrenoNone`, `RowSackCong`), the SMSS cap of the
records bundle and the SACK arguments of the run (`hsack`). -/
theorem classE3_sack_step (H : CTX) (hE3 : ClassE3 c c2 sg ack) (hT : ¬ Third c sg ack)
    (hsack : SackArg c decoded sack sack_len) :
    ReactionStep config.receive_bytes key net inc.agreed inc.start.isReopened
      (entries inc.log ++ Entry.received X m ::
        burstEs c.now.val (rttOf c sg.stamps ack tv) none none false)
      (lossSuffix c c2 c.now.val (ecnOn c)) := by
  have hak0 := classE3_ack_una H hE3
  obtain ⟨hiu, hnf, hf2, -⟩ := hE3
  have hak := ack_wire_una H hak0
  obtain ⟨hseg, -, -, -⟩ := TcpLayerTopDataGeneralGo.segRel_of_take H.dec H.seg_of
    (by rw [← H.bts_eq]; exact H.recv) H.rep
  have hnadv : ¬ c.send.una.val < ack.val := by rw [hak0]; exact Nat.lt_irrefl _
  have hr : rttOf c sg.stamps ack tv = none := by
    unfold TcpLayerTopDataGeneralGoRttInputs.rttOf; simp [hnadv]
  rw [hr]
  change ReactionStep config.receive_bytes key net inc.agreed inc.start.isReopened
    (entries inc.log ++ Entry.received X m ::
      TcpLayerTopDataProcBurst.optEntry (none : Option Nat)
        (fun n => Entry.report (X).t (.urgent n)))
    (lossSuffix c c2 (X).t (ecnOn c))
  have hft : HasFourTuple c.state := by rcases H.st with h0 | h0 | h0 <;> rw [h0] <;> trivial
  have hestL : established inc.agreed inc.proto = true :=
    TcpLayerTopCloseArriveClosingGoTiming.established_of_synAcked H.env H.match0 hft hiu
  have hsyn_max : c.send.iss.val < c.send.max.val := Nat.lt_of_lt_of_le hiu H.env.una_le_max
  have htime : ∀ e ∈ entries inc.log, e.time ≤ (X).t := by
    have hlast : (cs (slotRecordId at_ c)).getLast? = some inc := by rw [H.cs_nm]; simp
    have hmem : inc ∈ cs (slotRecordId at_ c) := List.mem_of_getLast? hlast
    have htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ c.now.val := by
      intro ev hev te hte
      have h1 := H.rel.clock_inv.host_time_le ev hev te hte
      have h2 : s.clock.val ≤ (tcpHostForm config.receive_bytes key).clock l now := by
        rw [H.rel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
      rw [H.now_eq]; omega
    exact TcpLayerTopRecoverable.entries_time_le_of_hostReads H.reads htimeH H.match0.in_names inc
      hmem
  have hrb := TcpLayerTopDataArriveQuietInputs.open_go_records_bundle (now := c.now) (bts := bts)
    (arv := arv) (m := m) (sg := sg) H.rel H.reads H.rows H.slot
    (H.st.imp_left fun hcw => by rw [hcw]; trivial) H.cs_nm H.match0 H.recs H.net_eq H.syn
  have hsmssCap : c.congestion.mss.val ≤
      smssCap (tcpLocalConfigOf config.receive_bytes key) net inc.agreed
        (entries inc.log ++ [Entry.received X m]) := by
    simpa [TcpLayerTopDataGeneralGoAdvCong.headEs, TcpLayerTopDataProcBurst.optEntry] using
      hrb.smss_cap hestL H.ret (arv.ce && rxInWin c arv.segment && ecnOn c)
        (sampOf c sg.stamps ack tv) none none []
  refine TcpLayerTopDataGeneralGoReactCong.same_ack_sack_entry_step config.receive_bytes key net
    (bufLaw laws) (runsLaw laws) (x := X) (m := m) H.env H.match0 hiu
    (fun hfw2 => by rcases H.st with h0 | h0 | h0 <;> rw [h0] at hfw2 <;> cases hfw2)
    H.go hseg rfl H.ackf H.syn hak ?_ (fun h => hnf (h.symm.trans hf2)) htime (ecnOn c) none
    H.recs.2.2.2 (ds := decoded.options) H.rep hsack hsmssCap
    (H.recs.1.rtoStrict hft hsyn_max) (H.recs.1.newrenoNone hft hsyn_max)
  intro hfin ⟨ht, hfl, hg⟩
  exact hT ⟨hak0, ht, fin_u8_false hseg hfin, hfl, hg⟩

#print axioms classE3_sack_step

open TcpLayerTopDataGeneralGoReact (lossSuffix) in
/-- **`cong_sync` of the processed row after a SACK entry on an ACK of nothing new** (no third
duplicate ACK): `TcpLayerTopDataGeneralGoSameAckEntry.same_ack_entry_cong_sync`, with the row
facts of the receive tail (`close_tail_any`) and the ACK check
(`arrive_ack_with_sync_total_detail_spec`); a duplicate-shaped arrival counts one more duplicate
on both sides (`same_ack_dup_iff`). -/
theorem classE3_sack_cong (H : CTX) (hE3 : ClassE3 c c2 sg ack) (hT : ¬ Third c sg ack) :
    Fld.cong_sync.holds (bufLaw laws) (runsLaw laws)
      (logOf l NM inc X m (rttOf c sg.stamps ack tv) none false
        (lossSuffix c c2 c.now.val (ecnOn c))) NM c'
      (incOf inc X m (rttOf c sg.stamps ack tv) none false
        (lossSuffix c c2 c.now.val (ecnOn c))) := by
  have hak0 := classE3_ack_una H hE3
  obtain ⟨hiu, hnf, hf2, -⟩ := hE3
  have hak := ack_wire_una H hak0
  obtain ⟨hseg, -, -, -⟩ := TcpLayerTopDataGeneralGo.segRel_of_take H.dec H.seg_of
    (by rw [← H.bts_eq]; exact H.recv) H.rep
  have hnadv : ¬ c.send.una.val < ack.val := by rw [hak0]; exact Nat.lt_irrefl _
  have hr : rttOf c sg.stamps ack tv = none := by
    unfold TcpLayerTopDataGeneralGoRttInputs.rttOf; simp [hnadv]
  rw [hr]
  have hft : HasFourTuple c.state := by rcases H.st with h0 | h0 | h0 <;> rw [h0] <;> trivial
  have hst3 : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck := H.st
  -- the receive tail keeps the ACK check's row
  obtain ⟨-, -, -, -, -, -, -, -, vsend, vagr, -, -, -, -, -, -, -, hshape, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.close_tail_any (bufLaw laws) (runsLaw laws) H.env hst3
      (ctx_recv_fin H) hseg H.rst H.syn H.ackf (ctx_verd H) H.go H.run
  have vcong : c'.congestion = c2.congestion := by rw [hshape]
  have vends : c'.ends = c2.ends := by rw [hshape]
  have vcold : c'.send_cold = c2.send_cold := by rw [hshape]
  have vhas : c'.has_rx_ack_window = c2.has_rx_ack_window := by rw [hshape]
  have vlast : c'.last_rx_ack_window = c2.last_rx_ack_window := by rw [hshape]
  -- the ACK check's row
  have hlift : seq.lift_seq c.send.una sg.ack = ok c.send.una := by
    have h := H.lift; rw [hak0] at h; exact h
  have flight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := H.env.flight_le
    rcases System.Platform.numBits_eq with width | width <;> rw [width] <;> omega
  obtain ⟨ack', step, actual, selected, liftAck, outside, inside, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec
      _ _ _ _ (bufLaw laws) (runsLaw laws) c sg sack sack_len H.env.state H.env.cold
      H.env.send_buf H.env.sacked H.env.iss_lo
      (by have := H.env.iss_le_una; have := H.env.una_le_max; have := H.env.max_lim; omega)
      H.env.iss_le_una H.env.una_le_max (le_of_lt H.env.max_lim)
      (by have := H.env.una_le_max; have := H.env.max_lim; omega) H.env.next_lim H.env.send_shift
      H.env.cong H.env.rtt_valid H.env.rtt_bounded flight
  rw [H.go] at selected
  obtain ⟨sameStep, sameRow⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj selected)
  subst sameStep sameRow
  rw [hlift] at liftAck
  have hack' : c.send.una = ack' := TcpLayerArrive.ok_inj liftAck
  rw [← hack'] at inside
  have range : c.send.una.val - c.send.max_window.val ≤ c.send.una.val ∧
      c.send.una.val ≤ c.send.max.val := ⟨Nat.sub_le _ _, H.env.una_le_max⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, una2, max2, -, -, -, -, ends2, agr2,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, has2, last2, -⟩ := inside range
  simp only [lt_self_iff_false, ↓reduceIte] at una2
  -- a duplicate ACK of RFC 5681 exactly when duplicate-shaped
  have hdupiff : isDuplicateAck inc.agreed inc.proto X = true ↔
      (sg.text = 0#usize ∧ ((sg.flags &&& arrive.FIN) != 0#u8) = false ∧
        c.send.una.val < c.send.max.val ∧ c.has_rx_ack_window = true ∧
        c.last_rx_ack_window = sg.window) := by
    cases hfx : arv.segment.header.flags.fin with
    | false =>
      exact TcpLayerTopDataGeneralGoReactCong.same_ack_dup_iff (bufLaw laws) (runsLaw laws) H.env
        H.match0 hft hseg hiu rfl H.ackf H.syn hfx hak
    | true =>
      have hfinB : ((sg.flags &&& arrive.FIN) != 0#u8) = true := by
        have h1 := TcpLayerArrive.has_fin sg.flags
        rw [TcpLayerTopCloseArriveSpec.arrive_has_spec] at h1
        exact (TcpLayerArrive.ok_inj h1).trans (by rw [← hseg.flags]; exact hfx)
      refine iff_of_false ?_ (fun h => by rw [hfinB] at h; exact Bool.noConfusion h.2.1)
      rw [TcpLayerTopCloseArriveOpenFinRfc.isDuplicateAck_fin_false inc.agreed inc.proto X hfx]
      decide
  have hls : lossSuffix c c2 c.now.val (ecnOn c) = lossSuffix c c' (X).t (ecnOn c) := by
    rw [show (X).t = c.now.val from rfl]
    unfold lossSuffix
    rw [vcong]
  show Fld.cong_sync.holds (bufLaw laws) (runsLaw laws) _ NM c'
    (procInc inc (Entry.received X m :: ([] ++ lossSuffix c c2 c.now.val (ecnOn c))))
  rw [hls]
  refine TcpLayerTopDataGeneralGoSameAckEntry.same_ack_entry_cong_sync (bufLaw laws) (runsLaw laws)
    (ur := []) H.env H.match0 H.recs.1 hiu H.go hseg rfl H.ackf hak
    (fun h => hT ⟨hak0, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩) hdupiff
    (fun h => hnf (h.symm.trans hf2)) (by rw [vsend, una2]) (by rw [vsend, max2])
    (by rw [vagr, agr2]) (by rw [vends, ends2]) vcong vcold (by rw [vhas, has2]) ?_ (Or.inl rfl)
  show c'.last_rx_ack_window.val = arv.segment.header.window.toNat
  rw [vlast, last2, hseg.window, UInt16.toNat_ofNat']
  have hb : sg.window.val < 65536 := sg.window.hBounds
  exact (Nat.mod_eq_of_lt hb).symm

#print axioms classE3_sack_cong

open TcpLayerTopDataGeneralGoReact (lossSuffix lossSuffix_reaction) in
/-- **Class E3 at a SACK entry** on an ACK of nothing new that is no third duplicate ACK (RFC 6675
section 5): as `classE3_third_out`, with the entry's loss reaction (`classE3_sack_step`,
`classE3_sack_cong`, `classE3_sack_ecn`) and the SACK arguments of the run (`hsack`). -/
theorem classE3_sack_out (H : CTX) (hE3 : ClassE3 c c2 sg ack) (hT : ¬ Third c sg ack)
    (hsack : SackArg c decoded sack sack_len) (hretx : RetxArmed c' s'.clock) :
    ∃ optRtt optCong emit rr, OUT optRtt optCong emit rr :=
  ⟨_, _, _, _, out_of_parts H hE3.1 hretx none false (lossSuffix c c2 c.now.val (ecnOn c))
    (lossSuffix_reaction c c2 c.now.val (ecnOn c)) (lossSuffix_nortt c c2 c.now.val (ecnOn c))
    (fun _ => TcpLayerTopCloseArrivePeerFinResidual.burst_single (Or.inl ⟨rfl, by
      cases ecnOn c <;> exact Nat.le_refl _⟩))
    (classE3_sack_step H hE3 hT hsack) (fun _ _ _ _ => ⟨none, ecnOn c, rfl⟩)
    (nonadv_reaction H hE3.1 (Nat.le_of_eq (congrArg UScalar.val (classE3_ack_una H hE3))))
    (classE3_sack_cong H hE3 hT) (fun _ => classE3_sack_ecn H hE3 hT)⟩

#print axioms classE3_sack_out

/-! ### `ProcOut` from `Out` -/

/-- **`ProcOut` of the processed row from `Out`** at any witnesses
(`TcpLayerTopCloseArriveClosingGoStep.close_go_procOut_of_parts`; the row's `ShiftOff` and the
peer's FIN of a CLOSE-WAIT row from its `RowReads`). -/
theorem procOut_of_out (H : CTX) {optRtt : Option Nat} {optCong : Option CongestionVars}
    {emit : Bool} {rr : List (Entry Msg)} (hout : OUT optRtt optCong emit rr) :
    ∃ ceHon q samp rest inc' urg,
      TcpLayerTopDataGeneralGo.ProcOut mem laws config key s' cs l
        ((tcpHostForm config.receive_bytes key).clock l now) at_ c c' init inc
        (openRx c c.now.val bts arv .process ceHon q samp) m rest inc' urg := by
  obtain ⟨hrs, hstep, hreact, hok, est⟩ := hout
  exact TcpLayerTopCloseArriveClosingGoStep.close_go_procOut_of_parts H.rel H.reads H.rows
    H.recs.2.1.shift_off H.slot H.st (fun _ => ctx_recv_fin H) H.cs_nm H.match0 H.env H.now_eq
    H.recv H.dec H.seg_of H.bts_eq H.rep H.disc H.net_eq H.loc H.dst H.src H.ret H.v1 H.v2 H.rst
    H.syn H.ackf H.ingress H.act H.go H.run H.lift H.tsval optRtt optCong emit rr hrs hstep hreact
    hok est

end Classes

end TcpLayerTopCloseArriveClosingGoClasses
