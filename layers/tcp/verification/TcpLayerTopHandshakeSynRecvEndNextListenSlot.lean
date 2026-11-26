import TcpLayerTopHandshakeSynRecvEndNextDefs
import TcpLayerTopHandshakeSynRecvEndNextListen
import TcpLayerTopHandshakeSynRecvListenRules
import TcpLayerTopHandshakeSynRecvBoundLocal
import TcpLayerTopTimersTickRfc

/-! # A passive SYN-RECEIVED back to LISTEN: the step's facts

`endNextStep_listen` builds `EndNextStep` (`TcpLayerTopHandshakeSynRecvEndNextDefs`)
for the return to LISTEN: the row after is `listenRow` (the row
`arrive.Conn.listen_again` makes, `listen_again_spec`) and the next log is
`listenNext`. It reads the SYN-RECEIVED row's slot as the invariant holds it
before the arrival; the arrival's own facts (the ended log's trace, the host
state after) come with the call.

Also here, for both cases of the step:

* `incReopens_end_next`: the record's logs with the ended log and a next
  log that is not reopened keep `IncReopens`, given the ended log was not a
  resumed one and, when it was reopened, its `ReopenOkUntimed` against the
  log before it.
* `cold_mask_clear_deferred_bits`: clearing `COLD_DEFERRED` keeps the
  `COLD_TX` and `COLD_RX` bits.

Three facts come in as hypotheses until `TcpLayerTopInv` keeps them (board,
Worker 2, 18:05 and 19:05): the returned LISTEN row's `unique_listen`
(`hlisten`), the record's latest passive OPEN awaiting the row's bound and
port (`hawait`), and that a SYN-RECEIVED log is not a resumed one (`hnres`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopHandshakeSynRecvEndNextDefs
open TcpLayerTopHandshakeSynRecvToListen TcpLayerTopHandshakeSynRecvEndNextListen

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynRecvEndNextListenSlot

/-! ## `IncReopens` with the ended log and the next one -/

theorem incReopens_end_next {M Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {tolPpm : Nat} (inc inc1 d : Inc M) :
    ∀ (init : List (Inc M)),
    IncReopens cfgOf secret tolPpm (init ++ [inc]) →
    inc.start.isResumed = false →
    inc1.start = inc.start →
    d.start ≠ .reopened →
    (∀ b, init.getLast? = some b → inc.start = .reopened → ∀ net, network b.pair = some net →
      ReopenOkUntimed cfgOf secret net tolPpm b.agreed b.proto inc1.agreed inc1.proto
        (proj (entries (resumedOwn [d.toConn])))) →
    IncReopens cfgOf secret tolPpm (init ++ [inc1, d])
  | [], _, _, _, hd, _ => ⟨fun h => absurd h hd, trivial⟩
  | [a], _, _, hs1, hd, hlast =>
    ⟨fun h net hnet => hlast a rfl (by rw [← hs1]; exact h) net hnet, ⟨fun h => absurd h hd, trivial⟩⟩
  | a :: b :: t, h, hnres, hs1, hd, hlast => by
    simp only [List.cons_append] at h ⊢
    refine ⟨fun hb net hnet => ?_, ?_⟩
    · have hown : resumedOwn ((t ++ [inc1, d]).map Inc.toConn) =
          resumedOwn ((t ++ [inc]).map Inc.toConn) := by
        cases t with
        | nil =>
          simp only [List.nil_append, List.map_cons, resumedOwn, hs1, hnres]
          simp
        | cons c t' => simp [resumedOwn]
      rw [hown]
      exact h.1 hb net hnet
    · have := incReopens_end_next inc inc1 d (b :: t) h.2 hnres hs1 hd (fun b' hb' => by
        apply hlast b'
        rw [List.getLast?_cons_cons]; exact hb')
      simpa only [List.cons_append] using this

/-! ## The LISTEN row's slot -/

private theorem cold_mask_clear_deferred_bits (cm : U8) :
    ((cm &&& ~~~conn.COLD_DEFERRED).val &&& conn.COLD_DEFERRED.val) = 0 ∧
    ((cm &&& ~~~conn.COLD_DEFERRED).val &&& conn.COLD_TX.val) = (cm.val &&& conn.COLD_TX.val) ∧
    ((cm &&& ~~~conn.COLD_DEFERRED).val &&& conn.COLD_RX.val) = (cm.val &&& conn.COLD_RX.val) := by
  have hand_val : ∀ a b : U8, (a.val &&& b.val) = (a.bv &&& b.bv).toNat := fun a b => by
    change a.bv.toNat &&& b.bv.toNat = (a.bv &&& b.bv).toNat
    rw [BitVec.toNat_and]
  refine ⟨?_, ?_, ?_⟩
  · rw [hand_val]
    change ((cm.bv &&& ~~~conn.COLD_DEFERRED.bv) &&& conn.COLD_DEFERRED.bv).toNat = 0
    rw [BitVec.and_assoc]
    have h0 : ~~~conn.COLD_DEFERRED.bv &&& conn.COLD_DEFERRED.bv = 0#8 := by
      simp only [conn.COLD_DEFERRED]; decide
    rw [h0, BitVec.and_zero]; rfl
  · rw [hand_val, hand_val]
    change ((cm.bv &&& ~~~conn.COLD_DEFERRED.bv) &&& conn.COLD_TX.bv).toNat = (cm.bv &&& conn.COLD_TX.bv).toNat
    rw [BitVec.and_assoc]
    have h1 : ~~~conn.COLD_DEFERRED.bv &&& conn.COLD_TX.bv = conn.COLD_TX.bv := by
      simp only [conn.COLD_DEFERRED, conn.COLD_TX]; decide
    rw [h1]
  · rw [hand_val, hand_val]
    change ((cm.bv &&& ~~~conn.COLD_DEFERRED.bv) &&& conn.COLD_RX.bv).toNat = (cm.bv &&& conn.COLD_RX.bv).toNat
    rw [BitVec.and_assoc]
    have h2 : ~~~conn.COLD_DEFERRED.bv &&& conn.COLD_RX.bv = conn.COLD_RX.bv := by
      simp only [conn.COLD_DEFERRED, conn.COLD_RX]; decide
    rw [h2]

theorem listenRow_deferred {Bf Rn : Type} (row : conn.Conn Bf Rn) (rs : conn.ReopenState) :
    ((listenRow row rs).cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 :=
  (cold_mask_clear_deferred_bits row.cold_mask).1

theorem listenRow_cold {Bf Rn : Type} (row : conn.Conn Bf Rn) (rs : conn.ReopenState)
    (hrs : rs.from_tw = false) (h : ColdMaskSound row) : ColdMaskSound (listenRow row rs) := by
  obtain ⟨_, htx, hrx⟩ := cold_mask_clear_deferred_bits row.cold_mask
  refine ⟨fun ht => ?_, fun hr => ?_⟩
  · show ((row.cold_mask &&& ~~~conn.COLD_DEFERRED).val &&& conn.COLD_TX.val) ≠ 0
    rw [htx]
    apply h.1
    simp only [coldTx, listenRow, Bool.or_eq_true, Bool.and_eq_true] at ht ⊢
    simp only [lt_self_iff_false, decide_false, Bool.false_eq_true, false_and, or_false] at ht
    tauto
  · show ((row.cold_mask &&& ~~~conn.COLD_DEFERRED).val &&& conn.COLD_RX.val) ≠ 0
    rw [hrx]
    apply h.2
    simp only [coldRx, listenRow, hrs, Bool.or_eq_true, Bool.false_eq_true, false_or, or_false] at hr ⊢
    tauto

theorem runsInv_empty {E : Type}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lw : PoolProofs.Lawful eR eM) (r : assemble.Runs E) (lo hi : Nat) :
    TcpLayerSackInv.RunsInv lw { r with len := 0#usize } lo hi := by
  refine ⟨Nat.zero_le _, ?_, ?_⟩
  · show TcpProtoSpec.SackRecovery.Apart (TcpLayerSackInv.boardOf (lw.view r.rows) 0#usize)
    simp [TcpLayerSackInv.boardOf, TcpProtoSpec.SackRecovery.Apart]
  · intro x hx
    simp [TcpLayerSackInv.boardOf] at hx

theorem ringWf_clear {B : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    (lw : PoolProofs.Lawful bR bM) (r : ring.Ring B) (h : RingWf lw r) :
    RingWf lw { r with start := 0#usize, len := 0#usize } := by
  obtain ⟨h1, _, _, _⟩ := h
  refine ⟨h1, by simp, fun hc => by simpa using hc, fun _ => ⟨by simp, by simp⟩⟩

/-- `SlotWf` holds after the row's clock moves forward (`row.now := n'`), as
`TcpLayerTopTimersTickNow.slotInv_now_bump` reads it. -/
theorem slotWf_now_bump {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {last : Option (Inc Msg)}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {n' : U64}
    (hwf : SlotWf laws config last l nm row) (hle : row.now.val ≤ n'.val) :
    SlotWf laws config last l nm { row with now := n' } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, hcl, hli, hft⟩ := hwf
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, hcl, fun hl => ?_, fun hf => ?_⟩
  · obtain ⟨a, inc, b, hm, c⟩ := hli hl
    exact ⟨a, inc, b, TcpLayerTopTimersTickRfc.rmi_now_bump hm hle, c⟩
  · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
      a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, inc, b, hm, c⟩ := hft hf
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
      a19, a20, le_trans a21 hle, le_trans a22 hle, le_trans a23 hle, le_trans a24 hle, a25,
      a26, a27, a28, a29.imp_right (fun hp => le_trans hp hle), inc, b,
      TcpLayerTopTimersTickRfc.rmi_now_bump hm hle, c⟩

/-- `SlotWf` of the LISTEN row against the next log. -/
theorem listenRow_slotWf {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {last : Option (Inc Msg)}
    {l l' : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {d : Inc Msg}
    (rs : conn.ReopenState) (hst : row.state = .SynReceived)
    (hwf : SlotWf laws config last l nm row)
    (hm' : RowMatchesInc (bufLaw laws) (runsLaw laws) l' nm (listenRow row rs) d) :
    SlotWf laws config (some d) l' nm (listenRow row rs) := by
  unfold SlotWf at hwf ⊢
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, _, a9, a10, a11, a12, a13, _, _, hF⟩ := hwf
  have hft : HasFourTuple row.state := by rw [hst]; trivial
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, hgen⟩ := hF hft
  refine ⟨ringWf_clear _ _ a1, ringWf_clear _ _ a2, a3, a4, a5, a6, a7,
    runsInv_empty _ _ _ _, a9, a10, a11, a12, a13, (fun h => by cases h),
    fun _ => ⟨by simp only [listenRow]; unfold conn.Timers.NONE; rfl, d, rfl, hm', hgen⟩,
    fun h => h.elim⟩

/-- `RowMatchesInc` reads neither `cold_mask` nor `changed`. -/
theorem rmi_cold_changed {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg} (cm : U8) (ch : Bool)
    (h : RowMatchesInc lwB lwE l nm row inc) :
    RowMatchesInc lwB lwE l nm { row with cold_mask := cm, changed := ch } inc := by
  cases h
  constructor <;> assumption

/-- `SlotWf` of a LISTEN row holds with any `cold_mask` and `changed`: a LISTEN
row's facts read neither. -/
theorem slotWf_listen_cold {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {last : Option (Inc Msg)}
    {l : List (CallsEv Msg)} {nm : Nat} {r : conn.Conn Bf Rn} (cm : U8) (ch : Bool)
    (hst : r.state = .Listen) (hwf : SlotWf laws config last l nm r) :
    SlotWf laws config last l nm { r with cold_mask := cm, changed := ch } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, _, hli, _⟩ := hwf
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, fun hc => ?_, fun hl => ?_,
    fun hf => ?_⟩
  · have hc' : r.state = .Closed := hc
    rw [hst] at hc'; cases hc'
  · obtain ⟨a, inc, b, hm, c⟩ := hli hl
    exact ⟨a, inc, b, rmi_cold_changed cm ch hm, c⟩
  · have hf' : HasFourTuple r.state := hf
    rw [hst] at hf'; exact hf'.elim

/-! ## `EndNextStep` for the return to LISTEN -/

/-- The return to LISTEN with the LISTEN row's cold mask `cm` and `changed`
flag as the row's step left them (`reset` refreshes the mask for an <RST>). -/
theorem endNextStep_listen_cm {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {now : U64} {at_ : Usize} {row : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {x : Rx} {m : RecvMore} (rs : conn.ReopenState)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hslot : SlotSome mem s at_ row)
    (hst : row.state = .SynReceived)
    (hop : row.opened = conn.Opened.Passive)
    (htw : row.reopen.from_tw = false)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hact : x.d.action = .toListen)
    (hxt : x.t = (tcpHostForm config.receive_bytes key).clock l now)
    (hfits : x.seg.header.dstPort = inc.pair.localSocket.port ∧
      x.seg.header.srcPort = inc.pair.remoteSocket.port ∧
      m.localAddress = inc.pair.localSocket.address)
    (hdispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair x.arrival (.tcb inc.pair))
    (hinc1_ok : (endInc inc x m).Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig)
    (hinc1_closed : ∃ net, network inc.pair = some net ∧
      EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net 0 tcpEndpointConfig
        inc.agreed (entries (endInc inc x m).log) inc.start.isReopened ∧
      NoPendingEndpointObligations tcpEndpointConfig inc.agreed
        (entries (endInc inc x m).log) inc.start.isReopened)
    (hinc1_syns : TcpProtoSpec.crossingSyns (endInc inc x m).proto = false →
      (∀ s1 ∈ TcpProtoSpec.ourSyns (endInc inc x m).proto,
        ∀ s2 ∈ TcpProtoSpec.ourSyns (endInc inc x m).proto,
        s1.wsValues.isEmpty = s2.wsValues.isEmpty) ∧
      (∀ s1 ∈ TcpProtoSpec.peerSyns (endInc inc x m).proto,
        ∀ s2 ∈ TcpProtoSpec.peerSyns (endInc inc x m).proto,
        s1.wsValues.isEmpty = s2.wsValues.isEmpty))
    (hclk' : s'.clock.val = max now.val s.clock.val)
    (howed : s'.owed = s.owed) (hstart : s'.owed_start = s.owed_start) (hlen : s'.owed_len = s.owed_len)
    (hkey : s'.key = s.key) (hturn : s'.turn = s.turn) (hrep : s'.reports_owed = s.reports_owed)
    (hadv : s'.advice_owed = s.advice_owed) (hdm : s'.deferred_mask = s.deferred_mask)
    (hda : s'.deferred_at = s.deferred_at)
    (hcnt : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows)
    (hother : ∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j)
    (n' : U64) (hn : row.now.val ≤ n'.val) (hn' : n'.val ≤ s'.clock.val)
    (cm : U8) (ch : Bool) (hcm : (cm.val &&& conn.COLD_DEFERRED.val) = 0)
    (hcold : ColdMaskSound { listenRow { row with now := n' } rs with cold_mask := cm, changed := ch })
    (hat : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows at_ = ok (some ({ listenRow { row with now := n' } rs with cold_mask := cm, changed := ch })))
    (hrs : rs.from_tw = false ∧ rs.tw_at_far = false)
    -- `settle_listen`'s keep branch: no other row listens on an overlapping bound.
    (hlisten : ∀ j r2, j ≠ at_ → SlotSome mem s j r2 →
      r2.state = .Listen → row.ends.local_port = r2.ends.local_port →
      bounds_overlap row.bound r2.bound = ok false ∧ bounds_overlap r2.bound row.bound = ok false) :
    EndNextStep mem laws config key s s' cs l now at_ row ({ listenRow { row with now := n' } rs with cold_mask := cm, changed := ch }) init inc x m
      (listenNext inc x m) := by
  set nm := slotRecordId at_ row with hnm_def
  have hft : HasFourTuple row.state := by rw [hst]; trivial
  have hnft : ¬ HasFourTuple ({ listenRow { row with now := n' } rs with cold_mask := cm, changed := ch }).state := id
  have hproto := listenNext_proto hm hst hop htw x m
  have hnres : inc.start.isResumed = false := hm.syn_recv_not_resumed hst
  have hf := hm.syn_recv_listen_carried hst hop htw
  dsimp only at hf
  obtain ⟨hnreop, _, _, hprojlc, haw_l, hall, _⟩ := hf
  have hawait : awaitsAt nm (toHostLog (l ++ [endEv nm inc.pair x m])) =
      some ⟨boundToAddr row.bound, UInt16.ofNat row.ends.local_port.val, none⟩ := by
    rw [toHostLog_append]
    exact (TcpLayerTopHandshakeHostLog.awaitsAt_snoc_non_open nm (toHostLog l)
      ⟨some inc.pair, none, .entry (.received x m)⟩ rfl).trans haw_l
  obtain ⟨net, hnet, hetu1, _⟩ := id hinc1_closed
  have hloc : ∀ a, boundToAddr row.bound = some a → net.localAddress = a := by
    refine TcpLayerTopHandshakeSynRecvBoundLocal.bound_local hm hst hop htw net
      (entries (endInc inc x m).log) ?_ (TcpLayerTopHandshakeSynRecvBoundLocal.openOk_of_trace hetu1)
    show (entries inc.log).Sublist (entries (inc.carried ++ (inc.own ++ [.entry (.received x m)])))
    rw [← List.append_assoc, TcpLayerTopHandshakeSynRecvBoundLocal.entries_append]
    exact List.sublist_append_left _ _
  have hv0 : ValidTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net 0 inc.agreed [] :=
    validTraceUntimed_nil _ _ _ _ _ hetu1.2.2.2.2.1
  have hrec := hR.1 nm hm.in_names
  rw [hcs_nm] at hrec
  have hnames : nm ∈ names (toHostLog (l ++ [endEv nm inc.pair x m])) := by
    rw [toHostLog_append, TcpLayerTopHandshakeHostLog.names_append]
    exact List.mem_append_left _ hm.in_names
  have hm0 : RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ [endEv nm inc.pair x m]) nm
      (listenRow { row with now := n' } rs) (listenNext inc x m) :=
    listenRow_match (TcpLayerTopTimersTickRfc.rmi_now_bump hm hn) hst hop htw x m rs hnames hawait
      (tcpLocalConfigOf config.receive_bytes) key net rfl hv0 hloc
  have hm' : RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ [endEv nm inc.pair x m]) nm
      ({ listenRow { row with now := n' } rs with cold_mask := cm, changed := ch }) (listenNext inc x m) :=
    rmi_cold_changed cm ch hm0
  have htn : (listenRow { row with now := n' } rs).timers.retransmit = seq.FAR ∧
      (listenRow { row with now := n' } rs).timers.persist = seq.FAR ∧
      (listenRow { row with now := n' } rs).timers.time_wait = seq.FAR ∧
      (listenRow { row with now := n' } rs).timers.ack = seq.FAR ∧
      (listenRow { row with now := n' } rs).timers.idle = seq.FAR := by
    simp only [listenRow]; unfold conn.Timers.NONE; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hwf := hRows.slot_wf at_ row hslot
  have hwfF := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
  refine
    { slot := hslot, syn_recv := hst, cs_nm := hcs_nm, match0 := hm, act := hact, xt := hxt,
      fits := hfits, dispatch := hdispatch, inc1_ok := hinc1_ok,
      inc1_closed := hinc1_closed, inc1_syns_ws := hinc1_syns,
      d_own := rfl, d_pair := rfl, d_not_ended := listenNext_not_ended hm hst hop htw x m,
      follows := follows_listenNext _ hm hst hop htw x m hact,
      d_ok := incOk_listenNext (tcpLocalConfigOf config.receive_bytes) key net hm hst hop htw hnet x m rfl hv0
        hloc,
      reopens := ?_, d_clean := ?_, d_syns_ws := ?_, list_end := ?_, to_end := ?_,
      clk := hclk', owed := howed, owed_start := hstart, owed_len := hlen, key_eq := hkey,
      turn := hturn, reports_owed := hrep, advice_owed := hadv, deferred_mask := hdm,
      deferred_at := hda, count := hcnt, other := hother, at_row := hat,
      not_closed := (fun h => by cases h), not_syn_sent := (fun h => by cases h),
      not_established := (fun h => by cases h),
      echo_negotiated := ⟨(hRows.echo_negotiated at_ row hslot).1, SavedEcho.inactive hrs.1⟩,
      generation := rfl, reset := rfl, reports_kept := ⟨rfl, rfl, rfl⟩, negative_advice := rfl,
      cold := hcold,
      now_le := hn',
      deferred_bit := fun h => absurd hcm h,
      rx_storage := rfl, rtt_config := rfl, from_tw := hrs.1,
      ends_eq := fun h => absurd h hnft,
      retrans_wf := hRows.retrans_limits_wf at_ row hslot,
      syn_una_iss := fun h => absurd h hnft, ts_offset := fun h => absurd h hnft,
      receive_shift := fun h => absurd h hnft,
      pre_sync := ⟨(fun h => by cases h),
        fun _ => ⟨rfl, rfl, rfl, hwfF.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩, fun h => by cases h⟩,
      send_max_le_buf := fun h => absurd h hnft,
      slot_wf := slotWf_listen_cold cm ch rfl (listenRow_slotWf rs hst (slotWf_now_bump (slotWf_of_rowsInv hRows hslot) hn) hm0),
      unique_listen := fun _ j r2 hj hs2 hl2 hport => hlisten j r2 hj hs2 hl2 hport,
      rto_floor := fun h => absurd htn.1 h, persist_floor := fun h => absurd htn.2.1 h,
      persist_at_una := fun h => absurd htn.2.1 h,
      fin_ready := fun h => by simp [listenRow] at h,
      start_clean := fun _ => by
        have hph : phase inc.agreed inc.proto = .synReceived := by
          rw [hm.phase_eq]; simp [rowPhase, hst]
        have hlog : (endInc inc x m).log = inc.log ++ [.entry (.received x m)] := by
          show inc.carried ++ (inc.own ++ [.entry (.received x m)]) =
            (inc.carried ++ inc.own) ++ [.entry (.received x m)]
          rw [List.append_assoc]
        have hne : phase inc.agreed (proj (entries (inc.log ++ [.entry (.received x m)]))) ≠ .start := by
          rw [Uniq.entries_append, Uniq.proj_append]
          exact phase_ne_start_of_synReceived _ _ _ hph
        show proj (entries (startPrefix inc.agreed (endInc inc x m).log)) = []
        rw [hlog, startPrefix_snoc _ _ _ hne]
        have hlc := hprojlc
        unfold listenCarried at hlc
        dsimp only at hlc
        rw [Uniq.entries_append, Uniq.proj_append] at hlc
        exact (List.append_eq_nil_iff.mp hlc).1,
      time_wait_exact := (fun h => by cases h), time_wait_only := fun _ => ⟨htn.2.2.1, hrs.2⟩,
      user_timeout_valid := fun h => absurd rfl h, idle_positive := fun h => absurd htn.2.2.2.2 h,
      idle_exact := ⟨by simp [listenRow, conn.Timers.NONE], fun _ => rfl, fun _ => ⟨rfl, rfl, rfl⟩,
        fun _ => ⟨by simp [keepAliveDeadline, listenRow], by simp [userTimeoutDeadline, listenRow]⟩⟩,
      wake_eq := by simp [listenRow, conn.Timers.NONE],
      owed_ready := fun h => absurd (by rw [hproto]; rfl : owedReplies (listenNext inc x m).agreed
        (listenNext inc x m).proto = []) h,
      ack_armed := fun idx rx hidx => by rw [hproto] at hidx; simp at hidx,
      rto_armed := fun t0 h => by
        rw [hproto] at h
        simp [earliestOutstanding, sndState, withPrefix, withPrefixAux, SndState.init] at h,
      zwp_armed := fun b h => by
        rw [hproto] at h
        simp [peerAckWindow, sndState, withPrefix, withPrefixAux, SndState.init] at h,
      fin_progress := (fun h => by cases h),
      unsent_progress := fun h => absurd h hnft }
  · exact incReopens_end_next inc (endInc inc x m) (listenNext inc x m) init hrec.2.2.2.1 hnres rfl
      (fun h => by cases h) (fun _ _ h => absurd h hnreop)
  · intro y m0 hcar
    have hc := listenNext_carried hm hst x m
    rw [hcar] at hc
    have hmem : Entry.received y m0 ∈ entries (listenCarried inc.agreed inc.log) := by
      rw [← hc]; simp [entries]
    exact (hall _ hmem).elim
  · rw [hproto]; intro _; exact ⟨fun s1 hs1 => by simp [ourSyns, txs] at hs1,
      fun s1 hs1 => by simp [peerSyns, rxs, withPrefix, withPrefixAux] at hs1⟩
  · -- The next log listens on the row's binding, which no other record's overlaps.
    intro aw haw nm' _ aw' haw'
    have h1 := TcpLayerTopHandshakeSynRecvListenRules.stateOf_listening_some _ _ _ _ haw
    rw [TcpLayerTopHandshakeHostLog.awaitsAt_snoc_non_open nm (toHostLog l)
      ⟨some inc.pair, none, .entry (.received x m)⟩ rfl, haw_l] at h1
    cases h1
    exact TcpLayerTopHandshakeSynRecvListenRules.no_overlap_of_rows hR hRows hslot hst hlisten haw'
  · -- No other record listens on an overlapping bound, so the log returns to LISTEN.
    intro _
    have hnb := TcpLayerTopHandshakeSynRecvListenRules.not_blocked_of_rows hR hRows hslot hst
      hlisten haw_l
    constructor
    · constructor
      · intro h
        cases h
      · exact fun h => (hnb h).elim
    · exact ⟨fun _ => hnb, fun _ => rfl⟩

/-- `endNextStep_listen_cm` with the cold mask `listen_again` leaves. -/
theorem endNextStep_listen {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {now : U64} {at_ : Usize} {row : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {x : Rx} {m : RecvMore} (rs : conn.ReopenState)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hslot : SlotSome mem s at_ row)
    (hst : row.state = .SynReceived)
    (hop : row.opened = conn.Opened.Passive)
    (htw : row.reopen.from_tw = false)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hact : x.d.action = .toListen)
    (hxt : x.t = (tcpHostForm config.receive_bytes key).clock l now)
    (hfits : x.seg.header.dstPort = inc.pair.localSocket.port ∧
      x.seg.header.srcPort = inc.pair.remoteSocket.port ∧
      m.localAddress = inc.pair.localSocket.address)
    (hdispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair x.arrival (.tcb inc.pair))
    (hinc1_ok : (endInc inc x m).Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig)
    (hinc1_closed : ∃ net, network inc.pair = some net ∧
      EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net 0 tcpEndpointConfig
        inc.agreed (entries (endInc inc x m).log) inc.start.isReopened ∧
      NoPendingEndpointObligations tcpEndpointConfig inc.agreed
        (entries (endInc inc x m).log) inc.start.isReopened)
    (hinc1_syns : TcpProtoSpec.crossingSyns (endInc inc x m).proto = false →
      (∀ s1 ∈ TcpProtoSpec.ourSyns (endInc inc x m).proto,
        ∀ s2 ∈ TcpProtoSpec.ourSyns (endInc inc x m).proto,
        s1.wsValues.isEmpty = s2.wsValues.isEmpty) ∧
      (∀ s1 ∈ TcpProtoSpec.peerSyns (endInc inc x m).proto,
        ∀ s2 ∈ TcpProtoSpec.peerSyns (endInc inc x m).proto,
        s1.wsValues.isEmpty = s2.wsValues.isEmpty))
    (hclk' : s'.clock.val = max now.val s.clock.val)
    (howed : s'.owed = s.owed) (hstart : s'.owed_start = s.owed_start) (hlen : s'.owed_len = s.owed_len)
    (hkey : s'.key = s.key) (hturn : s'.turn = s.turn) (hrep : s'.reports_owed = s.reports_owed)
    (hadv : s'.advice_owed = s.advice_owed) (hdm : s'.deferred_mask = s.deferred_mask)
    (hda : s'.deferred_at = s.deferred_at)
    (hcnt : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows)
    (hother : ∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j)
    (n' : U64) (hn : row.now.val ≤ n'.val) (hn' : n'.val ≤ s'.clock.val)
    (hat : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows at_ = ok (some (listenRow { row with now := n' } rs)))
    (hrs : rs.from_tw = false ∧ rs.tw_at_far = false)
    -- `settle_listen`'s keep branch: no other row listens on an overlapping bound.
    (hlisten : ∀ j r2, j ≠ at_ → SlotSome mem s j r2 →
      r2.state = .Listen → row.ends.local_port = r2.ends.local_port →
      bounds_overlap row.bound r2.bound = ok false ∧ bounds_overlap r2.bound row.bound = ok false) :
    EndNextStep mem laws config key s s' cs l now at_ row (listenRow { row with now := n' } rs) init inc x m
      (listenNext inc x m) :=
  endNextStep_listen_cm rs hR hRows hslot hst hop htw hcs_nm hm hact hxt hfits hdispatch
    hinc1_ok hinc1_closed hinc1_syns hclk' howed hstart hlen hkey hturn hrep hadv hdm hda hcnt hother
    n' hn hn' (listenRow { row with now := n' } rs).cold_mask (listenRow { row with now := n' } rs).changed
    (listenRow_deferred _ rs)
    (listenRow_cold { row with now := n' } rs hrs.1 (hRows.cold_mask_sound at_ row hslot)) hat hrs hlisten

end TcpLayerTopHandshakeSynRecvEndNextListenSlot
