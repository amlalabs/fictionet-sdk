import TcpLayerTopCloseArriveClosingGoStep
import TcpLayerTopDataArriveOtherGoCloseWait
import TcpLayerTopDataGeneralGoSameAckFields

/-! # `CloseGoInputs` by ACK class (`TcpLayerTopCloseArriveClosingGoInputs`)

`TcpLayerTopCloseArriveClosingGoStep.CloseGoInputs` for a CLOSING or LAST-ACK
row past the ACK check, split by the class of the ACK (old row `c`, the ACK
check's row `c2`, the ACK lifted to `ack`):

* `ClassS`: SND.UNA = ISS (a CLOSING row entered from SYN-RECEIVED).
* `ClassB`: ISS < SND.UNA, in fast recovery.
* `ClassC`: ISS < SND.UNA, outside fast recovery, an advancing ACK that enters it.
* `ClassE3`: ISS < SND.UNA, outside fast recovery, an ACK of nothing new that
  enters it (the third duplicate, or a SACK entry): the loss reaction
  `lossSuffix` follows the receive's own reactions.
* `ClassD`: ISS < SND.UNA, outside fast recovery and not entering it, an
  ECN-Echo cut (`eceCut`).
* `ClassA`: ISS < SND.UNA, outside fast recovery and not entering it, no ECN-Echo
  cut, an advancing ACK.
* `ClassE`: as `ClassA` with SEG.ACK = SND.UNA.
* `ClassF`: as `ClassA` with SEG.ACK < SND.UNA.

`Ctx` bundles the premises of `CloseGoInputs`; `Out` is its conclusion at
given witnesses. `closeGoInputs_holds` is the case split. For `ClassA`,
`ClassE` and `ClassF` the conclusion is `out_of_parts` (the processed row's
`ProcRowOk` by `close_go_procRowOk_reads`, its timing fields by
`close_go_timing_fields`) from the class's `AdvReactionOk`, `cong_sync` and
`ecn_sync` at the witnesses `rttOf`, the congestion record and no window cut.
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

set_option autoImplicit false

namespace TcpLayerTopCloseArriveClosingGoInputs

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
  rowsP : TcpLayerTopRowsInvPlus.RowsInvPlus mem laws config key s cs l
  nb : NotBeforeInv mem laws s cs l
  due : DueInv mem laws s cs l
  slot : SlotSome mem s at_ c
  st : c.state = .Closing ∨ c.state = .LastAck
  cs_nm : cs (slotRecordId at_ c) = init ++ [inc]
  match0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc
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
  net_eq : network inc.pair = some net
  loc : m.localAddress = inc.pair.localSocket.address
  dst : arv.segment.header.dstPort = inc.pair.localSocket.port
  src : arv.segment.header.srcPort = inc.pair.remoteSocket.port
  ret : arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood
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
    (incOf inc (xOf c bts arv sg ack tv) m optRtt optCong emit rr)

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

/-- **The assembly of `Out` for a class with no reaction after the receive's own**
(`rr = []`, the ACK check's row not in fast recovery): `ProcRowOk` of the processed row by
`TcpLayerTopCloseArriveClosingGoSyn.close_go_procRowOk_reads`, its RTT, retransmission and
timestamp fields by `TcpLayerTopCloseArriveClosingGoTiming.close_go_timing_fields` (no third
duplicate: `c2` is not in fast recovery), `no_pending_obl` by
`TcpLayerTopCloseArriveClosingGoReplies.close_go_no_pending_obl`, the ECN hold by
`close_go_ecn_hold_clock`, from the class's `AdvReactionOk`, `cong_sync` and `ecn_sync`. -/
theorem out_of_parts (H : CTX) (hnf2 : c2.congestion.recovery ≠ .Fast)
    (optCong : Option CongestionVars) (emit : Bool)
    (hreact : AdvReactionOk (tcpLocalConfigOf config.receive_bytes key) net inc.agreed
      (entries inc.log) X m (rttOf c sg.stamps ack tv) none optCong emit)
    (hcong : Fld.cong_sync.holds (bufLaw laws) (runsLaw laws)
      (logOf l NM inc X m (rttOf c sg.stamps ack tv) optCong emit []) NM c'
      (incOf inc X m (rttOf c sg.stamps ack tv) optCong emit []))
    (hecn : Fld.ecn_sync.holds (bufLaw laws) (runsLaw laws)
      (logOf l NM inc X m (rttOf c sg.stamps ack tv) optCong emit []) NM c'
      (incOf inc X m (rttOf c sg.stamps ack tv) optCong emit [])) :
    OUT (rttOf c sg.stamps ack tv) optCong emit [] := by
  sorry

/-! ### Class A: an advancing ACK outside fast recovery, no SACK entry, no ECN-Echo cut -/

/-- `AdvReactionOk` of class A: the congestion record the ACK check leaves, no window cut. -/
theorem classA_reaction (H : CTX) (hA : ClassA c c2 sg ack) :
    AdvReactionOk (tcpLocalConfigOf config.receive_bytes key) net inc.agreed (entries inc.log) X m
      (rttOf c sg.stamps ack tv) none (some (congOf c')) false := by
  sorry

/-- `cong_sync` of the processed row, class A. -/
theorem classA_cong (H : CTX) (hA : ClassA c c2 sg ack) :
    Fld.cong_sync.holds (bufLaw laws) (runsLaw laws)
      (logOf l NM inc X m (rttOf c sg.stamps ack tv) (some (congOf c')) false []) NM c'
      (incOf inc X m (rttOf c sg.stamps ack tv) (some (congOf c')) false []) := by
  sorry

/-- `ecn_sync` of the processed row, class A. -/
theorem classA_ecn (H : CTX) (hA : ClassA c c2 sg ack) :
    Fld.ecn_sync.holds (bufLaw laws) (runsLaw laws)
      (logOf l NM inc X m (rttOf c sg.stamps ack tv) (some (congOf c')) false []) NM c'
      (incOf inc X m (rttOf c sg.stamps ack tv) (some (congOf c')) false []) := by
  sorry

theorem classA_out (H : CTX) (hA : ClassA c c2 sg ack) :
    ∃ optRtt optCong emit rr, OUT optRtt optCong emit rr :=
  ⟨_, _, _, _, out_of_parts H hA.2.2.1 _ _ (classA_reaction H hA) (classA_cong H hA)
    (classA_ecn H hA)⟩

/-! ### Class E: SEG.ACK = SND.UNA, no SACK entry, no ECN-Echo cut -/

/-- `AdvReactionOk` of class E: no congestion record, no window cut. -/
theorem classE_reaction (H : CTX) (hE : ClassE c c2 sg ack) :
    AdvReactionOk (tcpLocalConfigOf config.receive_bytes key) net inc.agreed (entries inc.log) X m
      (rttOf c sg.stamps ack tv) none none false := by
  sorry

/-- `cong_sync` of the processed row, class E. -/
theorem classE_cong (H : CTX) (hE : ClassE c c2 sg ack) :
    Fld.cong_sync.holds (bufLaw laws) (runsLaw laws)
      (logOf l NM inc X m (rttOf c sg.stamps ack tv) none false []) NM c'
      (incOf inc X m (rttOf c sg.stamps ack tv) none false []) := by
  sorry

/-- `ecn_sync` of the processed row, class E. -/
theorem classE_ecn (H : CTX) (hE : ClassE c c2 sg ack) :
    Fld.ecn_sync.holds (bufLaw laws) (runsLaw laws)
      (logOf l NM inc X m (rttOf c sg.stamps ack tv) none false []) NM c'
      (incOf inc X m (rttOf c sg.stamps ack tv) none false []) := by
  sorry

theorem classE_out (H : CTX) (hE : ClassE c c2 sg ack) :
    ∃ optRtt optCong emit rr, OUT optRtt optCong emit rr :=
  ⟨_, _, _, _, out_of_parts H hE.2.2.1 _ _ (classE_reaction H hE) (classE_cong H hE)
    (classE_ecn H hE)⟩

/-! ### Class F: SEG.ACK < SND.UNA, no SACK entry, no ECN-Echo cut -/

/-- `AdvReactionOk` of class F: no congestion record, no window cut. -/
theorem classF_reaction (H : CTX) (hF : ClassF c c2 sg ack) :
    AdvReactionOk (tcpLocalConfigOf config.receive_bytes key) net inc.agreed (entries inc.log) X m
      (rttOf c sg.stamps ack tv) none none false := by
  sorry

/-- `cong_sync` of the processed row, class F. -/
theorem classF_cong (H : CTX) (hF : ClassF c c2 sg ack) :
    Fld.cong_sync.holds (bufLaw laws) (runsLaw laws)
      (logOf l NM inc X m (rttOf c sg.stamps ack tv) none false []) NM c'
      (incOf inc X m (rttOf c sg.stamps ack tv) none false []) := by
  sorry

/-- `ecn_sync` of the processed row, class F. -/
theorem classF_ecn (H : CTX) (hF : ClassF c c2 sg ack) :
    Fld.ecn_sync.holds (bufLaw laws) (runsLaw laws)
      (logOf l NM inc X m (rttOf c sg.stamps ack tv) none false []) NM c'
      (incOf inc X m (rttOf c sg.stamps ack tv) none false []) := by
  sorry

theorem classF_out (H : CTX) (hF : ClassF c c2 sg ack) :
    ∃ optRtt optCong emit rr, OUT optRtt optCong emit rr :=
  ⟨_, _, _, _, out_of_parts H hF.2.2.1 _ _ (classF_reaction H hF) (classF_cong H hF)
    (classF_ecn H hF)⟩

/-! ### The classes that wait -/

/-- Class S: SND.UNA = ISS (CLOSING entered from SYN-RECEIVED; the ACK of our SYN). -/
theorem classS_out (H : CTX) (hS : ClassS c c2 sg ack) :
    ∃ optRtt optCong emit rr, OUT optRtt optCong emit rr := by
  sorry

/-- Class B: in fast recovery (waits on CODEX's `repair_sack_sync`, fast-recovery-adv-reaction.md). -/
theorem classB_out (H : CTX) (hB : ClassB c c2 sg ack) :
    ∃ optRtt optCong emit rr, OUT optRtt optCong emit rr := by
  sorry

/-- Class C: an advancing ACK entering fast recovery (the SACK entry). -/
theorem classC_out (H : CTX) (hC : ClassC c c2 sg ack) :
    ∃ optRtt optCong emit rr, OUT optRtt optCong emit rr := by
  sorry

/-- Class E3: an ACK of nothing new entering fast recovery; `rr` is the loss reaction
(`TcpLayerTopDataGeneralGoReact.lossSuffix c c2 c.now.val reduced`). -/
theorem classE3_out (H : CTX) (hE3 : ClassE3 c c2 sg ack) :
    ∃ optRtt optCong emit rr, OUT optRtt optCong emit rr := by
  sorry

/-- Class D: the ECN-Echo cut (waits on reverse ECN). -/
theorem classD_out (H : CTX) (hD : ClassD c c2 sg ack) :
    ∃ optRtt optCong emit rr, OUT optRtt optCong emit rr := by
  sorry

end Classes

/-! ## The case split -/

/-- **`CloseGoInputs`** by ACK class (see the module comment). -/
theorem closeGoInputs_holds : TcpLayerTopCloseArriveClosingGoStep.CloseGoInputs := by
  intro M Bf Rn Rw Ow mem laws config key s s' cs l h now at_ c c2 c' init inc rs net bts arv m sg
    bytes netR decoded sack sack_len ce
    hrel hR hRowsP hNB hDue hslot hst hcs_nm hmatch0 env hnow hrecv hdec hsg hbts hrep hdisc hnc hce
    hnet hloc hdst hsrc hret hv1 hv2 hrst hsyn hack hingress hact hgo hrun hclk howed hstart hlen
    hkey hturn hrepo hadvo hdm hda hcnt hother hat ack tv hlift htv
  have H : Ctx mem laws config key s s' cs l h now at_ c c2 c' init inc rs net bts arv m sg bytes
      netR decoded sack sack_len ce ack tv :=
    ⟨hrel, hR, hRowsP, hNB, hDue, hslot, hst, hcs_nm, hmatch0, env, hnow, hrecv, hdec, hsg, hbts,
      hrep, hdisc, hnc, hce, hnet, hloc, hdst, hsrc, hret, hv1, hv2, hrst, hsyn, hack, hingress,
      hact, hgo, hrun, hclk, howed, hstart, hlen, hkey, hturn, hrepo, hadvo, hdm, hda, hcnt, hother,
      hat, hlift, htv⟩
  have hout : ∃ optRtt optCong emit rr,
      Out mem laws config key s' l at_ c c' inc net bts arv m sg ack tv optRtt optCong emit rr := by
    by_cases hS : c.send.una = c.send.iss
    · exact classS_out H hS
    have hiu : c.send.iss.val < c.send.una.val := by
      have h0 := env.iss_le_una
      have h1 : c.send.una.val ≠ c.send.iss.val := fun h2 => hS (UScalar.eq_of_val_eq h2)
      omega
    by_cases hB : c.congestion.recovery = .Fast
    · exact classB_out H ⟨hiu, hB⟩
    by_cases hent : c2.congestion.recovery = .Fast
    · by_cases hadv : c.send.una.val < ack.val
      · exact classC_out H ⟨hiu, hB, hent, hadv⟩
      · exact classE3_out H ⟨hiu, hB, hent, hadv⟩
    by_cases hD : eceCut c sg
    · exact classD_out H ⟨hiu, hB, hent, hD⟩
    rcases Nat.lt_trichotomy c.send.una.val ack.val with hlt | heq | hgt
    · exact classA_out H ⟨hiu, hB, hent, hD, hlt⟩
    · exact classE_out H ⟨hiu, hB, hent, hD, heq.symm⟩
    · exact classF_out H ⟨hiu, hB, hent, hD, hgt⟩
  obtain ⟨optRtt, optCong, emit, rr, hrr, hstep, hreact, hok⟩ := hout
  exact ⟨optRtt, optCong, emit, rr, hrr, hstep, hreact, hok⟩

end TcpLayerTopCloseArriveClosingGoInputs
