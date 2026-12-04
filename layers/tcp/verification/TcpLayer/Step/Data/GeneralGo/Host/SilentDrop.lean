import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.ArriveRfc
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Data.Arrive.Ack.ArriveResetCheckSyncSpec
import TcpLayer.Lemmas.Data.Arrive.RfcCore.Step.ArriveNonProcessStepRel
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Defs
import TcpLayer.Lemmas.Data.General.Go.Host.Take.TakeGeneralGoRow
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwGoTailShapeFull
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Handshake.SynSent.Drop.Spec.ReducedThisWindowSnocNp
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec

/-! # TcpLayerTopDataGeneralGoHost: the silent drop of a RST segment: the row and the step -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralClassify
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataArriveRst

open TcpLayerTopAssembly TcpLayerTopDataRfc TcpLayerTopDataRfcRx

open TcpLayerTopDataRfcHostRx TcpLayerTopDataUserHelpers TcpLayerTopDataArriveRfcCore

/-- An out-of-window reset or a segment missing its negotiated timestamp
leaves the selected row unchanged. At a quiet ESTABLISHED row the actual
host take writes that row back, retaining all observable host fields apart
from its effective clock. The general-route equation is explicit. -/
theorem take_general_silent_drop_row {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow) (netR : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (sy : Syns) (ce : Bool) (now : U64)
    {l : List (CallsEv Msg)} {decoded : fictionet_proto_tcp.segment.Decoded}
    {sg : arrive.Seg} {at_ : Usize} {c : conn.Conn Bf Rn}
    (hq : HostQueueInv mem laws s l)
    (hdec : fictionet_proto_tcp.segment.decode_received netR bytes = ok (.Ok decoded))
    (hsg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hign : syn_ignored sg.flags sy netR = ok false)
    (hfind : Tcp.find_for mem s netR decoded.fields.source_port
      decoded.fields.destination_port = ok (some at_))
    (hslot : SlotSome mem s at_ c)
    (hest : c.state = .Established)
    (hnow : c.now.val = max (callTime now) s.clock.val)
    (hquiet : ((c.timers.wake <= c.now) && (c.timers.wake < seq.FAR)) = false)
    (hfar : ((c.now = seq.FAR) && c.incarnation.tw_at_far) = false)
    (htx : RingWf (bufLaw laws) c.send_buffer)
    (hrx : RingWf (bufLaw laws) c.recv_buffer)
    (hnlo : 4294967296 ≤ c.recv.next.val) (hnhi : c.recv.next.val < 2 ^ 62)
    (hwnd : c.recv.edge.val - c.recv.next.val ≤ 1073741824)
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce' : Bool}
    (hroute : ∀ ends, arrive.Conn.arrive_open_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c decoded sg bytes ends ce c.now =
        arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce')
    (hdrop :
      ((Flags.ofNat sg.flags.val).rst = true ∧
        sg.seq.val ≠ c.recv.next.val % 4294967296 ∧
        ¬ rstInCurrentWindow 0 (c.recv.edge.val - c.recv.next.val)
          ((UInt32.ofNat sg.seq.val - UInt32.ofNat c.recv.next.val).toNat : Int)) ∨
      ((Flags.ofNat sg.flags.val).rst = false ∧
        TcpLayerTopDataGeneralOpenBranch.missingStamp c sg = true)) :
    ∃ sf, Tcp.take_general mem s netR bytes sy ce now = ok (.Row at_, sf) ∧
      TcpLayerTopDataGeneralDefs.TcpObsEq mem sf { s with clock := c.now } := by
  have run : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce' =
        ok (arrive.Reply.None, c) := by
    rcases hdrop with ⟨hrst, hseq, hout⟩ | ⟨hrst, hmissing⟩
    · obtain ⟨c', hr, _, _, _, _, _, _, _, _, _⟩ :=
        TcpLayerTopDataArriveAck.arrive_reset_check_sync_spec (bufLaw laws) (runsLaw laws)
          c sg.seq (by change c.state ≠ .SynReceived; rw [hest]; intro h; cases h) htx hrx hnhi
      have same := (TcpLayerArrive.arrive_reset_eq _ _ _ _ c c' sg.seq hnlo hnhi hwnd hr).2.2 hseq hout
      subst c'
      unfold arrive.Conn.arrive_open_general_with
      rw [TcpLayerArrive.has_rst, bind_ok, hrst]
      simp only [↓reduceIte, hr, bind_ok]
    · have inactive : c.state ≠ .SynReceived := by
        rw [hest]
        exact conn.State.noConfusion
      have hunsent := TcpLayerArrive.syn_ack_unsent_false
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        c (.inl inactive)
      unfold arrive.Conn.arrive_open_general_with
      rw [TcpLayerArrive.has_rst, bind_ok, hrst]
      simp only [Bool.false_eq_true, ↓reduceIte, hunsent, bind_ok, not_false_eq_true,
        decide_true, Bool.and_true]
      cases hs : c.agreed.stamps <;>
        simp only [TcpLayerTopDataGeneralOpenBranch.missingStamp, hs, Bool.false_and,
          Bool.true_and, Bool.false_eq_true] at hmissing
      simp only [bind_ok, uncurry_apply_pair, hmissing, Bool.true_and, ↓reduceIte]
      rw [← hs]
  obtain ⟨rows', takeRun, count, selected, other⟩ :=
    TcpLayerTopDataGeneralGoHost.take_general_go_row mem laws s netR bytes sy ce now
      hdec hsg hign hfind hslot hest hnow hquiet hfar hroute run
  have reports : (s.reports_owed || c.reports.pending || c.reports.pending) = s.reports_owed := by
    cases hs : s.reports_owed with
    | true => simp
    | false => rw [hq.reports_owed_sound hs at_ c hslot]; rfl
  have advice : (s.advice_owed || c.retrans.negative_advice_owed) = s.advice_owed := by
    cases hs : s.advice_owed with
    | true => simp
    | false => rw [hq.advice_owed_sound hs at_ c hslot]; rfl
  rw [reports, advice] at takeRun
  refine ⟨{ s with clock := c.now, rows := rows' }, takeRun, rfl, count, ?_⟩
  intro j
  by_cases same : j = at_
  · subst j
    obtain ⟨_, _, _, original⟩ := hslot
    exact selected.trans original.symm
  · exact other j same

/-- The actual silent-drop host certificate supplies the complete state
frame for the existing receive-history and timing step. -/
theorem take_general_silent_drop_step_rel {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {b : Bl}
    {netR : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {sy : Syns} {ce : Bool}
    {at_ : Usize} {row : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg}
    {rs : ReceiveState} {x : Rx} {m : RecvMore}
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hNB : NotBeforeInv mem laws s cs l) (hDue : DueInv mem laws s cs l)
    (hslot : SlotSome mem s at_ row) (hest : row.state = .Established)
    (hcs : cs (slotRecordId at_ row) = init ++ [inc])
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (env : TcpLayerTopDataGeneralClassify.OpenEnv (bufLaw laws) (runsLaw laws)
      row inc.agreed inc.proto rs)
    (hnow : row.now.val = max (callTime now) s.clock.val)
    (source : ∃ sf, Tcp.take_general mem s netR bytes sy ce now = ok (.Row at_, sf) ∧
      TcpLayerTopDataGeneralDefs.TcpObsEq mem sf { s with clock := row.now })
    (hdrop : x.d.action = .dropSilent) (hce : x.d.ceHonored = false)
    (hinv : x.d.invalidate = TcpLayerTopDataGeneralRx.rxInv row x.seg)
    (hnc : crossingSynAck inc.proto x = false)
    (hq : x.d.queued = rs.queued)
    (hxt : x.t = (tcpHostForm config.receive_bytes key).clock l now)
    (hb : tcpReading.below (downs h) (.record b) =
      .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (x.input m)))
    (hfits : x.seg.header.dstPort = inc.pair.localSocket.port ∧
      x.seg.header.srcPort = inc.pair.remoteSocket.port ∧ m.localAddress = inc.pair.localSocket.address)
    (hret : x.arrival.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (hdispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair x.arrival (.tcb inc.pair))
    (hchallenge : ChallengeArrivalOk (tcpLocalConfigOf config.receive_bytes key)
      tcpEndpointConfig inc.agreed (entries inc.log) x)
    (hrecv : ∀ net, network inc.pair = some net →
      RecvOk net (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto x) :
    let r := tcpHostForm config.receive_bytes key
    let ev : CallsEv Msg := .host (.conn (slotRecordId at_ row)
      ⟨some inc.pair, none, .entry (.received x m)⟩)
    ∃ sf, Tcp.take_general mem s netR bytes sy ce now = ok (.Row at_, sf) ∧
      TcpTopRel mem laws config key sf (l ++ [ev]) (h ++ [.below b]) ∧
      r.At (r.clock l now) [ev] ∧ OnTime r l [ev] (r.clock l now) (r.clock l now) := by
  intro r ev
  obtain ⟨sf, run, obs⟩ := source
  let rows := sf.rows
  let final : Tcp M Bf Rn Rw Ow := { s with clock := row.now, rows := rows }
  have heq : sf = final := by
    have eq := congrArg (fun host : Tcp M Bf Rn Rw Ow => ({ host with rows := sf.rows } : Tcp M Bf Rn Rw Ow)) obs.1
    exact eq
  rw [heq] at run obs
  refine ⟨final, run, ?_⟩
  have hft : HasFourTuple row.state := by rw [hest]; trivial
  have hne : x.d.action ≠ .process := by rw [hdrop]; decide
  have hts : row.agreed.stamps = conn.Stamps.On →
      ∀ tc, tsState inc.agreed (inc.proto ++ [.received x]) = some tc →
        tc.st.tsRecent = UInt32.ofNat row.ts_recent.val ∧
        tc.st.lastAckSent = UInt32.ofNat row.last_ack_sent.val ∧
        tc.lastRecordMs = row.recv_cold.ts_recent_at.val ∧
        (tc.st.tsRecentValid = false →
          TcpProtoSpec.tsIdleLimitMs < row.now.val - row.recv_cold.ts_recent_at.val) ∧
        row.last_ack_sent.val ≤ row.recv.next.val ∧
        row.recv.edge.val - row.last_ack_sent.val ≤ 1073741824 := by
    intro hon tc htc
    have hon' : TcpLayerTopDataGeneralRx.rxTsOn row = true := by
      simp only [TcpLayerTopDataGeneralRx.rxTsOn, hon]
    have kept := TcpLayerTopDataGeneralRx.tsState_snoc_open_stay inc.agreed inc.proto row row x
      env.peer_syn env.paws env.ts_now env.ts_some env.ts_sync hinv hne rfl rfl rfl (le_refl _) hon' tc htc
    have someTs := env.ts_some hon'
    cases old : tsState inc.agreed inc.proto with
    | none => rw [old] at someTs; cases someTs
    | some prior =>
      obtain ⟨_, _, _, _, _, _, priorFacts⟩ := hm.ts_sync hft hon
      have priorBounds := priorFacts prior old
      exact ⟨kept.1, kept.2.1, kept.2.2.1, kept.2.2.2, priorBounds.2.2.2.2⟩
  apply arrive_nonProcess_step_rel (hlast_ka := rfl) (s' := final) (row' := row)
    (hrel := hrel) (hR := hR) (hRows := hRows) (hNB := hNB) (hDue := hDue)
    (hslot := hslot) (hft := hft)
    (hnot_tw := by rw [hest]; intro h0; cases h0)
    (hph_ne := by rw [env.phase]; intro h0; cases h0)
    (hcs_nm := hcs) (hmatch0 := hm) (hact := Or.inr hdrop) (hnc := hnc)
    (hq := fun rs' hrs => by rw [env.rcv] at hrs; cases hrs; exact hq)
    (hxt := hxt) (hb := hb) (hfits := hfits) (hretRoute := hret)
    (hdispatch := hdispatch)
    (hchallenge := hchallenge) (hrecv := hrecv) (hs'_clk := hnow)
    (hs'_cnt := obs.2.1) (hs'_other := fun j _ => obs.2.2 j)
    (hs'_at := by obtain ⟨_, _, _, read⟩ := hslot; exact (obs.2.2 at_).trans read)
    (hchal := env.challenge_le) (hnow' := le_refl _) (hnow_ge := le_refl _)
    (hcold' := env.cold) (howes_mono := id) (hack_mono := id)
    (hreply_owes := by intro impossible; rw [hdrop] at impossible; cases impossible)
    (hreply_ack := by intro impossible; rw [hdrop] at impossible; cases impossible)
    (hts_sync' := hts)
    (hece_sync' := by
      rw [TcpLayerTopHandshakeSynSentDropSpec.eceOn_snoc_rx hce hne]
      exact (hm.ecn_sync hft).2.2.2.1)
  all_goals rfl

#print axioms take_general_silent_drop_step_rel

#print axioms take_general_silent_drop_row

end TcpLayerTopDataArriveRst
