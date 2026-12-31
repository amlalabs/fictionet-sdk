import TcpLayer.Lemmas.Data.Take.Predicted.HostAckState
import TcpLayer.Lemmas.TakeGeneral.RowQuiet
import TcpLayer.Lemmas.Cookie.ConfirmQuiet

/-! # `takeGeneral` answers on a pure ACK for a row outside ESTABLISHED (`TcpLayerTopDataTakePredictedHostAckState`)

The converse of `take_general_ack_state_run`:

* `arrive_row_with_ack_state_rev`: when `arrive_open_general` answers on the
  ticked row, `arrive_row_with_mtu` answers the same.
* `take_general_ack_state_total`: for a decoded ACK past SND.UNA that selects
  a row in SYN-RECEIVED, FIN-WAIT-1, CLOSE-WAIT, CLOSING or LAST-ACK with no
  timer due, when `arrive_open_general` on the row at the call's clock
  answers no reply, `takeGeneral` answers the row.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopDataTakePredictedHostAckState

open TcpLayerArrive (ok_inj bind_ok_inv uscalar_lt_iff uscalar_le_iff)

section row

variable {B E : Type}
  (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- `arrive_row_with_mtu` on a row in one of these states (after its tick), for a
segment with neither SYN nor RST, no SACK blocks and no CE mark, answers what
`arrive_open_general` answers on the ticked row, once `start_wait` ran on it. -/
theorem arrive_row_with_ack_state_rev {mtu : U32} (row c1 X : conn.Conn B E) (key : Std.Array U8 32#usize) {micros : Std.U64}
    (d : fictionet_proto_tcp.segment.Decoded) (seg : arrive.Seg) (bytes : Slice U8)
    (net : fictionet_proto_tcp.segment.Network) (sp dp : U16) (twOffers : Bool) (now : U64)
    (rep : arrive.Reply)
    (htick : TcpLayerTopDataGeneralRowWith.rowTick bR bM eR eM row now = ok c1)
    (hst : AckState c1.incarnation.state) (hsack : d.options.sack_len = 0#u8)
    (hsyn : (TcpProtoSpec.Flags.ofNat seg.flags.val).syn = false)
    (hrst : (TcpProtoSpec.Flags.ofNat seg.flags.val).rst = false)
    (hgen : arrive.Conn.arrive_open_general bR bM eR eM c1 seg bytes = ok (rep, X)) :
    arrive_row_with_mtu bR bM eR eM row key micros d seg bytes net sp dp false twOffers now mtu =
      ok (rep, TcpEffect.waitedRow X) := by
  obtain ⟨hopen, hne, htw, -, -, -⟩ := ackState_facts hst
  rw [TcpLayerTopDataGeneralRowWith.arrive_row_with_open_spec _ _ _ _ row c1 key d seg bytes net sp dp
    false twOffers now htick hopen]
  refine (congrArg TcpEffect.thenWaits (a₂ := ok (rep, X)) ?_).trans (TcpEffect.thenWaits_ok rep X)
  have fresh := TcpLayerTopDataArriveAck.arrive_time_wait_syn_freshness_ne bR bM eR eM c1 seg twOffers htw
  obtain ⟨cb, hcb⟩ : ∃ cb, arrive.Conn.crossing_awaited bR bM eR eM c1 = ok cb :=
    ⟨_, TcpEffect.crossing_awaited_read bR bM eR eM c1⟩
  rw [TcpEffect.arrive_open_with_open_eq bR bM eR eM c1 d seg bytes false twOffers fresh rfl hcb]
  have hopt : TcpEffect.withOptions c1 d seg false = false := by
    unfold TcpEffect.withOptions
    rw [hsack]
    simp
  rw [hopt]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [TcpEffect.arrive_open_eq_general_of_not_established bR bM eR eM c1 seg bytes hne, hgen, bind_ok]
  cases cb
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rfl
  · simp only [↓reduceIte]
    rw [TcpEffect.crossing_awaited_read] at hcb
    have hsr : c1.incarnation.state = .SynReceived ∧ c1.incarnation.send_cold.crossing = .Awaited := by
      cases hs : c1.incarnation.state <;> cases hc : c1.incarnation.send_cold.crossing <;>
        simp only [hs, hc] at hcb <;> first | exact ⟨rfl, rfl⟩ | cases ok_inj hcb
    have hgen' := hgen
    rw [TcpEffect.arrive_open_general_eq] at hgen'
    have unmarked := TcpLayerTopHandshakeSynRecvKeepsAwaited.generalKeepsAwaited bR bM eR eM c1 X seg
      bytes _ _ false rep hsr.1 (by rw [hsr.2]; nofun)
      (fun _ checks => ⟨fun _ => hsyn, TcpEffect.OpenReads.synEnds_of_no_syn c1
        ((TcpLayerArrive.ok_inj (checks.readSyn.symm.trans (TcpLayerArrive.has_syn _))).trans hsyn)⟩) hrst hgen'
    show (do let row2 ← arrive.Conn.crossing_syn_ack bR bM eR eM X seg; ok (rep, row2)) = ok (rep, X)
    rw [TcpLayerArrive.crossing_syn_ack_inactive bR bM eR eM X seg unmarked, bind_ok]

end row

variable {M Bf Rn Rw Ow : Type}

/-- `takeGeneral` on a decoded segment with neither SYN nor RST, an ACK past
SND.UNA and no SACK blocks, that selects a row in SYN-RECEIVED, FIN-WAIT-1,
CLOSE-WAIT, CLOSING or LAST-ACK with no timer due and no TIME-WAIT expiry
pending, at the host's clock: when `arrive_open_general` on the row at the
call's clock answers no reply, `takeGeneral` answers the row. -/
theorem take_general_ack_state_total {mtu : U32}
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (s1 : Tcp M Bf Rn Rw Ow) (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (sy : Syns) (traffic : U8)
    (unmarked : TcpEffect.ceOf traffic = false) (now1 : U64) (d : fictionet_proto_tcp.segment.Decoded) (seg : arrive.Seg)
    (at_ : Usize) (row : conn.Conn Bf Rn) (ack : U64) (X : conn.Conn Bf Rn)
    (hclk : s1.clock = now1)
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok d))
    (hsg : arrive.seg_of d (Slice.len bytes) = ok seg)
    (hflg : (seg.flags &&& ((((((arrive.SYN ||| arrive.RST) ||| arrive.FIN) ||| arrive.URG) |||
        arrive.ECE) ||| arrive.CWR) ||| arrive.ACK)) = arrive.ACK)
    (hlu : seq.lift_seq row.incarnation.send.una seg.ack = ok ack)
    (hlt : row.incarnation.send.una < ack)
    (hfind : Tcp.find_for mem s1 net d.fields.source_port d.fields.destination_port = ok (some at_))
    (hslot : SlotSome mem s1 at_ row) (hst : AckState row.incarnation.state)
    (hquiet : ((row.timers.wake <= now1) && (row.timers.wake < seq.FAR)) = false)
    (hfar : row.tw_at_far = false)
    (hsack : d.options.sack_len = 0#u8)
    (hgen : arrive.Conn.arrive_open_general mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst
        { row with now := if now1 > row.now then now1 else row.now } seg bytes = ok (.None, X)) :
    ∃ sg, TcpEffect.takeGeneral mem s1 net bytes sy traffic now1 mtu = ok (.Row at_, sg) := by
  have hrow : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows at_ = ok (some row) := by
    obtain ⟨-, -, -, h⟩ := hslot; exact h
  obtain ⟨hsyn, hrstb, -, -, -, -, hackb⟩ := TcpLayerTopDataGeneralPredictedSpec.pred_has seg.flags hflg
  obtain ⟨-, hsyn0, hrst0, -⟩ := TcpLayerArrive.predicted_flags_bits seg.flags hflg
  set c1 : conn.Conn Bf Rn := { row with now := if now1 > row.now then now1 else row.now } with hc1
  have hc1st : AckState c1.incarnation.state := hst
  obtain ⟨-, hne, htw, hcl, hli, hss⟩ := ackState_facts hst
  obtain ⟨rows2, htick, hcnt2, hread2at, hread2⟩ :=
    tick_row_for_take_live mem laws s1 at_ row now1 hrow hcl hquiet hfar
  set s2 : Tcp M Bf Rn Rw Ow := { s1 with
    rows := rows2
    reports_owed := s1.reports_owed || row.reports.pending
    advice_owed := s1.advice_owed || row.retrans.negative_advice_owed } with hs2
  have hwo : Tcp.row_would_owe_reset mem s2 at_ seg = ok false := by
    by_cases hsr : row.incarnation.state = .SynReceived
    · obtain ⟨low, hlow⟩ : ∃ low, seq.sub0 c1.incarnation.send.una c1.incarnation.send.max_window = ok low :=
        ⟨_, TcpEffect.sub0_eq _ _⟩
      have run := TcpLayerRowWouldOweReset.of_run mem (s := s2) (.synReceived (row := c1) hread2at hrstb hsr hackb hlu hlow)
      rw [run]
      unfold TcpLayerRowWouldOweReset.synReceivedAcceptable
      have : ¬ (ack ≤ c1.incarnation.send.una) := by
        intro h; change ack ≤ row.incarnation.send.una at h
        have := (uscalar_le_iff _ _).mp h; have := (uscalar_lt_iff _ _).mp hlt; omega
      simp [this]
    · exact TcpLayerRowWouldOweReset.synchronized_eq mem (s := s2) hread2at hcl hli hss hsr
  obtain ⟨o3, back2, hrow_r, hmut_r⟩ := laws.rows.1 rows2 at_
  rw [hread2at] at hrow_r; obtain rfl := ok_inj hrow_r
  have hopening := TcpEffect.syn_would_owe_reset_quiet mem seg d.options.mss net mtu (host := s2) hread2at hss hli
  have hsc : Tcp.step_clock mem s1 now1 = ok (now1, s1) :=
    TcpLayerStepClock.step_clock_at_clock mem hclk
  have hign : syn_ignored seg.flags sy net = ok false := by
    simp only [TcpEffect.syn_ignored_eq]
    rw [hsyn, bind_ok]; rfl
  have hrt : TcpLayerTopDataGeneralRowWith.rowTick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c1 now1 = ok c1 := by
    unfold TcpLayerTopDataGeneralRowWith.rowTick
    have hq1 : ((c1.timers.wake <= now1) && (c1.timers.wake < seq.FAR)) = false := hquiet
    have hng : ¬ (now1 > c1.now) := by
      show ¬ (now1 > (if now1 > row.now then now1 else row.now))
      by_cases h : now1 > row.now
      · simp only [h, ↓reduceIte]; exact Nat.lt_irrefl _
      · simp only [h, ↓reduceIte, not_false_eq_true]
    simp only [hq1, Bool.false_eq_true, ↓reduceIte, hng]
  have hmut2 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s2.rows at_ =
      ok (some c1, back2) := hmut_r
  have selectedHandoff := TcpEffect.time_wait_handoff_non_tw_eq mem s2 at_ net
    d.fields.source_port d.fields.destination_port seg d.options.mss mtu c1 hread2at htw
  exact ⟨_, TcpLayerTakeGeneralRowQuiet.row_quiet mem hsc hdec hsg hign hfind htick selectedHandoff
    ((owedLaw laws).as_ref _) (fun _ => ⟨hwo, hopening⟩) hmut2 laws.rows
    (unmarked ▸ arrive_row_with_ack_state_rev _ _ _ _ c1 c1 X s2.key d seg bytes net
      d.fields.source_port d.fields.destination_port _ now1 .None hrt hc1st hsack hsyn0 hrst0 hgen)
    hli⟩

#print axioms arrive_row_with_ack_state_rev
#print axioms take_general_ack_state_total

end TcpLayerTopDataTakePredictedHostAckState
