import StackProofs.Top.Glue.PollEntryTcpMtuReplay
import StackProofs.Top.Glue.PollEntryTcpEventMtuOpenActive
import StackProofs.Top.Glue.PollEntryTcpEventMtuOpenPassive
import StackProofs.Top.Glue.PollEntryTcpEventMtuAccept

/-! Concrete `1500 -> 576` coexistence witnesses, fixed-MTU impossibility,
`LayerSyncStep`, `ChainInv`, and `sync_sockets_slow` replay for dynamic TCP
device MTU histories (`TcpEventMtuOpenRel` and `DynamicTcpEventMtuInv`):
1. `fixed_mtu_coexistence_impossible`: no single fixed `deviceMtu` satisfies
   `RowMatchesInc deviceMtu` simultaneously for an IPv4 row with
   `receive_mss = 1460#u64` and an IPv4 row with `receive_mss = 536#u64`.
2. `active_open_after_1500_to_576_witness`: from a fixed-MTU `1500#u32` history
   with an existing unaffected IPv4 row and a closed slot, applies native
   `Tcp.set_device_mtu ... 576#u32` followed by native `Tcp.host_call`
   `.OpenActive`, proving coexistence of the surviving row (`receive_mss = 1460#u64`,
   `openMtu = 1500#u32`) and the new `SynSent` row (`receive_mss = 536#u64`,
   `send_mss = 536#u64`, `congestion.mss = 536#u64`, `path_mss = seq.FAR`,
   `openMtu = 576#u32`) inside `TcpEventMtuOpenRel`.
3. `passive_syn_accept_after_1500_to_576_witness`: from a fixed-MTU `1500#u32`
   history with an existing unaffected IPv4 row and a `Listen` row opened BEFORE
   the MTU change, applies native `Tcp.set_device_mtu ... 576#u32` followed by
   native `(tcpTakes mem).arrive` on an IPv4 `<SYN>`, proving coexistence of the
   surviving row (`1460#u64` at `1500#u32`) and the accepted `SynReceived` row
   (`536#u64` at `576#u32`, tied to `rx.t = eff.val`) inside `TcpEventMtuOpenRel`.
4. `dynamicTcpEventMtuInv_syncStep`, `chain_outer_tcp_event_mtu_sync_step`,
   `sync_sockets_slow_tcp_event_mtu_reaches_and_live`, and
   `sync_sockets_slow_then_active_open_event_rel`: connect `TcpEventMtuOpenRel`
   to `LayerSyncStep`, outer `ChainInv`, and `InterfaceOf.sync_sockets_slow`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_tcp fictionet_stack
open Machines Machines.Calls Machines.Storage
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowsInvPlus TcpLayerTopJoin
open TcpLayerTopHandshakeArriveListenSyn

set_option autoImplicit false

namespace StackGlue.Poll

/-! ## Section 1: Concrete IPv4 MTU/MSS arithmetic and fixed-MTU impossibility -/

section MtuCoexistence

private theorem deviceMss_v4_1500 (s d : U32) :
    TcpEffect.deviceMss (.V4 s d) 1500#u32 = 1460#u64 := by
  apply UScalar.eq_of_val_eq
  rw [TcpEffect.deviceMss_val]
  simp [TcpEffect.deviceMssNat]

private theorem deviceMss_v4_576 (s d : U32) :
    TcpEffect.deviceMss (.V4 s d) 576#u32 = 536#u64 := by
  apply UScalar.eq_of_val_eq
  rw [TcpEffect.deviceMss_val]
  simp [TcpEffect.deviceMssNat]

private theorem sendMss_v4_576 (s d : U32) :
    TcpEffect.lesser (TcpEffect.defaultSendMss (.V4 s d))
      (TcpEffect.deviceMss (.V4 s d) 576#u32) = 536#u64 := by
  rw [deviceMss_v4_576]
  unfold TcpEffect.defaultSendMss TcpEffect.lesser
  rw [conn.DEFAULT_MSS_V4_eq]
  simp

private theorem deviceMss_v4_indep (s0 d0 s1 d1 : U32) (mtu : U32) :
    TcpEffect.deviceMss (.V4 s0 d0) mtu = TcpEffect.deviceMss (.V4 s1 d1) mtu := by
  unfold TcpEffect.deviceMss
  by_cases h0 : mtu = 0#u32 <;> simp [h0]

private theorem validDeviceMtu_576 : ValidDeviceMtu 576#u32 :=
  Or.inr ⟨by decide, by decide⟩

private theorem eventMtuAt_after_setDeviceMtu_snoc (initMtu newMtu : U32)
    (log0 : List TcpSettleEv) (ev : CallsEv Msg) :
    let dynLog' := log0.map TcpDynamicMtuEv.settle ++ [.setDeviceMtu newMtu, .settle (.base ev)]
    eventMtuAt initMtu dynLog' (toHostLog (project log0)).length = newMtu ∧
    ∀ i < (toHostLog (project log0)).length, eventMtuAt initMtu dynLog' i = initMtu := by
  intro dynLog'
  let dynLog1 := log0.map TcpDynamicMtuEv.settle ++ [.setDeviceMtu newMtu]
  have hsplit : dynLog' = dynLog1 ++ [.settle (.base ev)] := by simp [dynLog', dynLog1]
  have hproj1 : projectDynamicMtu dynLog1 = log0 := by
    simp [dynLog1, projectDynamicMtu_append, projectDynamicMtu_map_settle, projectDynamicMtu_setDeviceMtu]
  have heff1 : effectiveMtu initMtu dynLog1 = newMtu := by
    simp [dynLog1, effectiveMtu_append, effectiveMtu_map_settle, effectiveMtu_setDeviceMtu]
  constructor
  · rw [hsplit]
    unfold eventMtuAt
    rw [dynHostMtuList_append, effectiveMtu_append initMtu dynLog1, heff1]
    have hl1 : dynHostMtuList initMtu dynLog1 = (toHostLog (project log0)).map (·, initMtu) := by
      simp [dynLog1, dynHostMtuList_append, dynHostMtuList_map_settle, dynHostMtuList_setDeviceMtu]
    rw [hl1, List.getElem?_append_right (by simp), List.length_map, Nat.sub_self]
    simp only [dynHostMtuList, List.append_nil, List.getElem?_map, effectiveMtu]
    cases (hostEvsOfSettle (.base ev))[0]? <;> rfl
  · intro i hi
    have hstep1 := eventMtuAt_append_left initMtu dynLog1 [.settle (.base ev)] (i := i)
      (by rw [hproj1]; exact hi)
    have hstep2 := eventMtuAt_append_setDeviceMtu initMtu newMtu (log0.map TcpDynamicMtuEv.settle)
      (by rw [projectDynamicMtu_map_settle]; exact hi)
    rw [hsplit, hstep1, hstep2]
    exact eventMtuAt_map_settle initMtu log0 i

private theorem fixed_witness_to_mtu {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
    {initMtu newMtu : U32} {s0 : Tcp M Bf Rn Rw Ow} {log0 : List TcpSettleEv} {h0 : List LayerEvSettle}
    (rel0 : OpenResolutionRelWithSettle mem laws config key cookieKey initMtu s0 log0 h0) :
    let dynLog1 := log0.map TcpDynamicMtuEv.settle ++ [.setDeviceMtu newMtu]
    let sMtu : Tcp M Bf Rn Rw Ow := { s0 with device_mtu := newMtu }
    ∃ cs0,
      let incMtu0 : Nat → Nat → U32 := fun _ _ => initMtu
      MtuHostReads config.receive_bytes key cookieKey incMtu0 (eventMtuAt initMtu dynLog1)
        (toHostLog (project (projectDynamicMtu dynLog1))) cs0 ∧
      MtuRowsInv mem laws config key incMtu0 sMtu cs0 (project (projectDynamicMtu dynLog1)) ∧
      MtuRecordsInv incMtu0 laws sMtu cs0 ∧
      MtuNotBeforeInv incMtu0 mem laws sMtu cs0 (project (projectDynamicMtu dynLog1)) ∧
      MtuDueInv incMtu0 mem laws sMtu cs0 (project (projectDynamicMtu dynLog1)) := by
  intro dynLog1 sMtu
  obtain ⟨_, _, topInv, _, _, _, _⟩ := rel0
  obtain ⟨cs0, hreads0, ⟨hrows0, hrecs0⟩, hnb0, hdue0⟩ := topInv.witness
  let incMtu0 : Nat → Nat → U32 := fun _ _ => initMtu
  have hproj : projectDynamicMtu dynLog1 = log0 := by
    simp [dynLog1, projectDynamicMtu_append, projectDynamicMtu_map_settle, projectDynamicMtu_setDeviceMtu]
  have hMtuReads0 : MtuHostReads config.receive_bytes key cookieKey incMtu0 (fun _ => initMtu)
      (toHostLog (project log0)) cs0 :=
    (mtuHostReads_const_iff config.receive_bytes key cookieKey initMtu (toHostLog (project log0)) cs0).mpr hreads0
  have hMtuReads1 : MtuHostReads config.receive_bytes key cookieKey incMtu0 (eventMtuAt initMtu dynLog1)
      (toHostLog (project log0)) cs0 := by
    refine ⟨hMtuReads0.1, fun i ev hi => ?_, hMtuReads0.2.2.1, hMtuReads0.2.2.2.1,
      hMtuReads0.2.2.2.2.1, hMtuReads0.2.2.2.2.2.1, hMtuReads0.2.2.2.2.2.2.1,
      hMtuReads0.2.2.2.2.2.2.2.1, hMtuReads0.2.2.2.2.2.2.2.2⟩
    have hlt : i < (toHostLog (project log0)).length := (List.getElem?_eq_some_iff.mp hi).1
    have hEqMtu : eventMtuAt initMtu dynLog1 i = initMtu := by
      rw [eventMtuAt_append_setDeviceMtu initMtu newMtu (log0.map TcpDynamicMtuEv.settle)
        (by rw [projectDynamicMtu_map_settle]; exact hlt)]
      exact eventMtuAt_map_settle initMtu log0 i
    rw [hEqMtu]
    exact hMtuReads0.2.1 i ev hi
  have hMtuRows0 : MtuRowsInv mem laws config key incMtu0 s0 cs0 (project log0) :=
    ⟨hrows0.count_ok, hrows0.rows, hrows0.reopen_no_syn_data, hrows0.listen_start_clean,
      hrows0.all_syns_ws, hrows0.slot_wf,
      fun nm hnm inc hinc hno => let hc := hrows0.closed_inc_ended nm hnm inc hinc hno; ⟨hc.1, hc.2.1⟩,
      hrows0.unique_tcb, hrows0.reopen_saved_sync, hrows0.gen_mono,
      hrows0.handOffs_complete, hrows0.handoff_recipient, hrows0.handoff_isn_floor⟩
  have hMtuNb0 : MtuNotBeforeInv incMtu0 mem laws s0 cs0 (project log0) :=
    ⟨hnb0.rto_floor, hnb0.persist_floor, hnb0.persist_at_una, hnb0.time_wait_exact,
      hnb0.time_wait_only, hnb0.user_timeout_valid, hnb0.idle_positive_and_eligible,
      hnb0.idle_deadlines_exact, hnb0.rtt_min_floor, hnb0.timers_wake_eq⟩
  have hMtuDue0 : MtuDueInv incMtu0 mem laws s0 cs0 (project log0) :=
    ⟨hdue0.owed_conn_replies, hdue0.active_open_syn_due, hdue0.ack_deadline_armed,
      hdue0.unacked_rto_armed, hdue0.unacked_retransmit_armed, hdue0.zwp_armed,
      hdue0.fin_queued_progress, hdue0.fin_queued_ready, hdue0.unsent_progress,
      hdue0.pending_reset_tracked, hdue0.pending_report_pullable⟩
  obtain ⟨hr1, hrc1, hnb1, hdue1⟩ :=
    mtuWitness_of_same_fields (s' := sMtu) hMtuRows0 hrecs0.records hMtuNb0 hMtuDue0 rfl rfl rfl rfl
  refine ⟨cs0, ?_, ?_, hrc1, ?_, ?_⟩
  · rw [hproj]; exact hMtuReads1
  · rw [hproj]; exact hr1
  · rw [hproj]; exact hnb1
  · rw [hproj]; exact hdue1

/-- No single fixed `deviceMtu` can satisfy `RowMatchesInc deviceMtu` simultaneously
for an IPv4 row whose `receive_mss` is `1460#u64` (opened under MTU `1500`) and an
IPv4 row whose `receive_mss` is `536#u64` (opened or accepted under MTU `576`). -/
theorem fixed_mtu_coexistence_impossible
    {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm0 nm1 : Nat}
    {row0 row1 : conn.Conn Bf Rn} {inc0 inc1 : Inc Msg}
    {s0 d0 s1 d1 : U32}
    (hft0 : HasFourTuple row0.state) (hft1 : HasFourTuple row1.state)
    (hv40 : row0.ends.network = .V4 s0 d0) (hv41 : row1.ends.network = .V4 s1 d1)
    (hmss0 : row0.incarnation.agreed.receive_mss = 1460#u64)
    (hmss1 : row1.incarnation.agreed.receive_mss = 536#u64) :
    ¬ ∃ fixedMtu : U32,
        RowMatchesInc fixedMtu lwB lwE l nm0 row0 inc0 ∧
        RowMatchesInc fixedMtu lwB lwE l nm1 row1 inc1 := by
  rintro ⟨fixedMtu, hrm0, hrm1⟩
  have e0 : row0.incarnation.agreed.receive_mss = TcpEffect.deviceMss (.V4 s0 d0) fixedMtu := by
    simpa [hv40] using hrm0.receive_mss_ok hft0
  have e1 : row1.incarnation.agreed.receive_mss = TcpEffect.deviceMss (.V4 s1 d1) fixedMtu := by
    simpa [hv41] using hrm1.receive_mss_ok hft1
  rw [hmss0] at e0
  rw [hmss1] at e1
  have hEq : (1460#u64 : U64) = 536#u64 :=
    e0.trans ((deviceMss_v4_indep s0 d0 s1 d1 fixedMtu).trans e1.symm)
  exact absurd (congrArg UScalar.val hEq) (by decide)

/-- First concrete active OPEN coexistence witness after `1500 -> 576`:
starting from any fixed-MTU `1500#u32` history containing an unaffected IPv4
four-tuple row `j0 ≠ at_` and a fresh closed slot `at_`, executes native
`Tcp.set_device_mtu ... 576#u32` followed by native `Tcp.host_call` `.OpenActive`
on an IPv4 endpoint pair, proving:
1. Both rows coexist in the evolving `TcpEventMtuOpenRel` history (`row0` keeps
   `receive_mss = 1460#u64` at `openMtu = 1500#u32`; `row'` is `SynSent` with
   `receive_mss = 536#u64`, `send_mss = 536#u64`, `congestion.mss = 536#u64`,
   `path_mss = seq.FAR` at `openMtu = 576#u32`).
2. Historical event indices retain `1500#u32` while the new OPEN index carries
   `576#u32`.
3. No single fixed `deviceMtu` satisfies `RowMatchesInc` for both rows simultaneously. -/
theorem active_open_after_1500_to_576_witness
    {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
    {s0 : Tcp M Bf Rn Rw Ow} {log0 : List TcpSettleEv} {h0 : List LayerEvSettle}
    (rel0 : OpenResolutionRelWithSettle mem laws config key cookieKey 1500#u32 s0 log0 h0)
    (j0 at_ : Usize) (hj0_ne : j0 ≠ at_)
    (row0 row : conn.Conn Bf Rn) (src0 dst0 : U32)
    (hslot0 : SlotSome mem s0 j0 row0)
    (hft0 : HasFourTuple row0.state)
    (hv40 : row0.ends.network = .V4 src0 dst0)
    (now : U64) (la ra : addresses.Address) (lp rp : U16)
    (la4 ra4 : U32) (data : Slice U8)
    (hnet : network_of la ra = ok (some (.V4 la4 ra4)))
    (hslot : SlotSome mem s0 at_ row)
    (hcl : row.state = .Closed)
    (hrst : row.reset = conn.Reset.None)
    (hgen : s0.generation ≠ core.num.U64.MAX)
    (hrep0 : row.reports.pending = false)
    (hconf : Tcp.connect_conflicts mem s0 at_ { network := .V4 la4 ra4, local_port := lp, remote_port := rp } = ok false)
    (href : user.Conn.open_active_refusal row { network := .V4 la4 ra4, local_port := lp, remote_port := rp } = ok none)
    (howed : Tcp.owed_matches_ends mem s0 { network := .V4 la4 ra4, local_port := lp, remote_port := rp } = ok false) :
    ∃ (sMtu s' : Tcp M Bf Rn Rw Ow) (g : U64) (row' : conn.Conn Bf Rn) (ev : CallsEv Msg),
      let dynLog' := log0.map TcpDynamicMtuEv.settle ++ [.setDeviceMtu 576#u32, .settle (.base ev)]
      let l' := project (projectDynamicMtu dynLog')
      Tcp.set_device_mtu mem s0 576#u32 = ok sMtu ∧
      Tcp.host_call mem sMtu now (.OpenActive at_ la lp ra rp) =
        ok (.Named { row := at_, generation := g }, s') ∧
      s'.device_mtu = 576#u32 ∧
      SlotSome mem s' j0 row0 ∧
      row0.incarnation.agreed.receive_mss = 1460#u64 ∧
      SlotSome mem s' at_ row' ∧
      row'.incarnation.state = .SynSent ∧
      row'.incarnation.agreed.receive_mss = 536#u64 ∧
      row'.incarnation.agreed.send_mss = 536#u64 ∧
      row'.incarnation.congestion.mss = 536#u64 ∧
      row'.incarnation.send_cold.path_mss = seq.FAR ∧
      TcpEventMtuOpenRel mem laws config key cookieKey 1500#u32 s' dynLog'
        (h0 ++ [.above (.call (.inl (.OpenActive at_ la lp ra rp, data))),
                .up (.answer (.inl (.Named { row := at_, generation := g }, [])))]) ∧
      eventMtuAt 1500#u32 dynLog' (toHostLog (project log0)).length = 576#u32 ∧
      (∀ i < (toHostLog (project log0)).length, eventMtuAt 1500#u32 dynLog' i = 1500#u32) ∧
      ∃ cs' incMtu' inc0 inc',
        MtuHostReads config.receive_bytes key cookieKey incMtu' (eventMtuAt 1500#u32 dynLog') (toHostLog l') cs' ∧
        MtuRowsInv mem laws config key incMtu' s' cs' l' ∧
        MtuRecordsInv incMtu' laws s' cs' ∧
        MtuNotBeforeInv incMtu' mem laws s' cs' l' ∧
        MtuDueInv incMtu' mem laws s' cs' l' ∧
        rowMtuOf incMtu' cs' (slotRecordId j0 row0) = 1500#u32 ∧
        rowMtuOf incMtu' cs' (slotRecordId at_ row') = 576#u32 ∧
        RowMatchesInc 1500#u32 (bufLaw laws) (runsLaw laws) l' (slotRecordId j0 row0) row0 inc0 ∧
        RowMatchesInc 576#u32 (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ row') row' inc' ∧
        ¬ ∃ fixedMtu : U32,
          RowMatchesInc fixedMtu (bufLaw laws) (runsLaw laws) l' (slotRecordId j0 row0) row0 inc0 ∧
          RowMatchesInc fixedMtu (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ row') row' inc' := by
  let sMtu : Tcp M Bf Rn Rw Ow := { s0 with device_mtu := 576#u32 }
  have hset : Tcp.set_device_mtu mem s0 576#u32 = ok sMtu := tcp_set_device_mtu_eq.mpr rfl
  have rel1 := (TcpEventMtuOpenRel.of_fixed rel0).set_device_mtu validDeviceMtu_576 hset
  let dynLog1 := log0.map TcpDynamicMtuEv.settle ++ [.setDeviceMtu 576#u32]
  have heff576 : effectiveMtu 1500#u32 dynLog1 = 576#u32 := by
    simp [dynLog1, effectiveMtu_append, effectiveMtu_map_settle, effectiveMtu_setDeviceMtu]
  have hpos : 0 < (TcpEffect.deviceMss (.V4 la4 ra4) (effectiveMtu 1500#u32 dynLog1)).val := by
    rw [heff576, deviceMss_v4_576]; decide
  have hconf1 : Tcp.connect_conflicts mem sMtu at_ { network := .V4 la4 ra4, local_port := lp, remote_port := rp } = ok false := by
    simpa [TcpEffect.Tcp.connect_conflicts_eq, sMtu] using hconf
  have howed1 : Tcp.owed_matches_ends mem sMtu { network := .V4 la4 ra4, local_port := lp, remote_port := rp } = ok false := by
    simpa [TcpEffect.Tcp.owed_matches_ends_eq, sMtu] using howed
  obtain ⟨g, row', s', ev, hcall, hdev', hslot', hst', hends', hrmss', hsmss', hcg', hpath',
      hother', hrel', hwit⟩ :=
    rel1.step_open_active now at_ la lp ra rp data (.V4 la4 ra4) row hnet
      (by simp [TcpEffect.V6Device]) hpos hslot hcl hrst hgen hrep0 hconf1 href howed1
  rw [heff576] at hdev' hrmss' hsmss'
  rw [deviceMss_v4_576] at hrmss'
  rw [sendMss_v4_576] at hsmss'
  rw [hsmss'] at hcg'
  have hslot0' : SlotSome mem s' j0 row0 := (hother' j0 row0 hj0_ne).mpr hslot0
  obtain ⟨cs0, hr0, hrows0, hrecs0, hnb0, hdue0⟩ := fixed_witness_to_mtu (newMtu := 576#u32) rel0
  obtain ⟨inc', hr', hrows', hrecs', hnb', hdue', hrmtu_new, hrm_new, _⟩ :=
    hwit cs0 (fun _ _ => 1500#u32) hr0 hrows0 hrecs0 hnb0 hdue0
  have hdyn_eq : log0.map TcpDynamicMtuEv.settle ++ [.setDeviceMtu 576#u32, .settle (.base ev)] =
      dynLog1 ++ [.settle (.base ev)] := by simp [dynLog1]
  have hrow0_matched := ((hrows'.slot_wf j0 row0 hslot0').connected hft0).matched
  obtain ⟨inc0, -, hrm0_mtu, -⟩ := hrow0_matched
  have hrid_ne : slotRecordId j0 row0 ≠ slotRecordId at_ row' := fun heq =>
    hj0_ne (congrArg fictionet_interface_streams.tcp.TcpName.row (tcpNameId_inj heq))
  let cs' : Nat → List (Inc Msg) := fun n =>
    if n = slotRecordId at_ row' then [inc']
    else if n ∈ names (toHostLog (project (projectDynamicMtu dynLog1))) then cs0 n else []
  let incMtu' : Nat → Nat → U32 := fun n _ =>
    if n = slotRecordId at_ row' then effectiveMtu 1500#u32 dynLog1 else 1500#u32
  have hrmtu0 : rowMtuOf incMtu' cs' (slotRecordId j0 row0) = 1500#u32 := by
    simp [rowMtuOf, incMtu', hrid_ne]
  have hrm0 : RowMatchesInc 1500#u32 (bufLaw laws) (runsLaw laws)
      (project (projectDynamicMtu (dynLog1 ++ [.settle (.base ev)]))) (slotRecordId j0 row0) row0 inc0 :=
    hrmtu0 ▸ hrm0_mtu
  have hrmtu_new' : rowMtuOf incMtu' cs' (slotRecordId at_ row') = 576#u32 :=
    hrmtu_new.trans heff576
  have hrm_new' : RowMatchesInc 576#u32 (bufLaw laws) (runsLaw laws)
      (project (projectDynamicMtu (dynLog1 ++ [.settle (.base ev)]))) (slotRecordId at_ row') row' inc' :=
    heff576 ▸ hrm_new
  have hmss0 : row0.incarnation.agreed.receive_mss = 1460#u64 := by
    have h1 := hrm0.receive_mss_ok hft0
    rw [hv40, deviceMss_v4_1500] at h1
    exact h1
  have hft' : HasFourTuple row'.state := by
    show HasFourTuple row'.incarnation.state; rw [hst']; trivial
  have hv4' : row'.ends.network = .V4 la4 ra4 := congrArg conn.Ends.network hends'
  obtain ⟨hev_new, hev_old⟩ := eventMtuAt_after_setDeviceMtu_snoc 1500#u32 576#u32 log0 ev
  refine ⟨sMtu, s', g, row', ev, hset, hcall, hdev', hslot0', hmss0, hslot', hst', hrmss',
    hsmss', hcg', hpath', by simpa only [hdyn_eq] using hrel', hev_new, hev_old,
    cs', incMtu', inc0, inc', ?_, ?_, hrecs', ?_, ?_, hrmtu0, hrmtu_new', ?_, ?_, ?_⟩
  · simpa only [hdyn_eq] using hr'
  · simpa only [hdyn_eq] using hrows'
  · simpa only [hdyn_eq] using hnb'
  · simpa only [hdyn_eq] using hdue'
  · simpa only [hdyn_eq] using hrm0
  · simpa only [hdyn_eq] using hrm_new'
  · exact fixed_mtu_coexistence_impossible hft0 hft' hv40 hv4' hmss0 hrmss'

/-- First concrete passive SYN accept coexistence witness after `1500 -> 576`:
starting from any fixed-MTU `1500#u32` history containing BOTH an existing
unaffected IPv4 four-tuple row `j0 ≠ at_` AND a `Listen` row `at_` opened BEFORE
the MTU change, executes native `Tcp.set_device_mtu ... 576#u32` followed by
native `(tcpTakes mem).arrive` on an incoming IPv4 `<SYN>`, proving:
1. The pre-change listener transitions to `SynReceived` with
   `receive_mss = 536#u64`, `now = eff`, and `rx.t = eff.val` at `openMtu = 576#u32`.
2. The existing unaffected row `j0` stays seated verbatim with
   `receive_mss = 1460#u64` at `openMtu = 1500#u32`.
3. Historical event indices retain `1500#u32` while the accepted SYN index
   carries `576#u32`.
4. No single fixed `deviceMtu` satisfies `RowMatchesInc` for both rows simultaneously. -/
theorem passive_syn_accept_after_1500_to_576_witness
    {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
    {s0 : Tcp M Bf Rn Rw Ow} {log0 : List TcpSettleEv} {h0 : List LayerEvSettle}
    (rel0 : OpenResolutionRelWithSettle mem laws config key cookieKey 1500#u32 s0 log0 h0)
    (j0 at_ : Usize) (hj0_ne : j0 ≠ at_)
    (row0 row : conn.Conn Bf Rn) (src0 dst0 : U32)
    (hslot0 : SlotSome mem s0 j0 row0)
    (hft0 : HasFourTuple row0.state)
    (hv40 : row0.ends.network = .V4 src0 dst0)
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (srcA dstA : addresses.Address) (src4 dst4 : U32)
    (bytes : Slice U8) (syns : Syns) (ce : Bool)
    (segIn : TcpProtoSpec.SegmentIn)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : TcpProtoSpec.Segment)
    (hnet_of : network_of srcA dstA = ok (some (.V4 src4 dst4)))
    (hdec : fictionet_proto_tcp.segment.decode_received (.V4 src4 dst4) bytes = ok (.Ok decoded))
    (hign : syn_ignored decoded.fields.flags syns (.V4 src4 dst4) = ok false)
    (hfind : Tcp.find_for mem s0 (.V4 src4 dst4) decoded.fields.source_port decoded.fields.destination_port = ok (some at_))
    (hslot : SlotSome mem s0 at_ row)
    (hlis : row.state = .Listen)
    (hrst : seg.header.flags.rst = false)
    (hack : seg.header.flags.ack = false)
    (hsyn : seg.header.flags.syn = true)
    (hfin : seg.header.flags.fin = false)
    (hrec_raw : TcpProtoSpec.Received (TcpLayerTopHandshakeArriveBase.netOf (.V4 src4 dst4)) (tcpOcts bytes.val) (.accept seg))
    (hseg_hdr : seg.header =
      { srcPort := UInt16.ofNat decoded.fields.source_port.val
        dstPort := UInt16.ofNat decoded.fields.destination_port.val
        seq := UInt32.ofNat decoded.fields.sequence.val
        ack := UInt32.ofNat decoded.fields.acknowledgment.val
        dataOffset := decoded.fields.data_offset.val
        reserved := decoded.fields.reserved.val
        flags := TcpProtoSpec.Flags.ofNat decoded.fields.flags.val
        window := UInt16.ofNat decoded.fields.window.val
        checksum := UInt16.ofNat decoded.fields.checksum.val
        urgent := UInt16.ofNat decoded.fields.urgent.val })
    (hmss_oc : TcpProtoSpec.OptionChoice seg.mssValues (decoded.options.mss.map (·.val)))
    (hws_oc : TcpProtoSpec.OptionChoice seg.wsValues (decoded.options.window_scale.map (·.val)))
    (hts_oc : TcpProtoSpec.OptionChoice seg.tsValues
      (decoded.options.timestamps.map fun ts => (UInt32.ofNat ts.value.val, UInt32.ofNat ts.echo.val)))
    (hsp_oc : TcpSegmentRfc.isYes decoded.options.sack_permitted = seg.hasSackPermitted)
    (hsegIn_bytes : segIn.bytes = tcpOcts bytes.val)
    (hsegIn_loc : segIn.ip.localAddress = tcpToAddr dstA)
    (hsegIn_opts : segIn.ip.ipOptions = [])
    (hsourceMatch : segIn.facts.sourceUnspecified = unspecifiedSource (tcpToAddr srcA))
    (hsegIn_ret : segIn.facts.returnRoute = none)
    (hdisc_false : TcpProtoSpec.discardsSyn
      ({ segment := seg, broadcastDestination := segIn.facts.broadcastDestination,
         sourceValid := segIn.facts.sourceValid, more := segIn.facts.more,
         ce := segIn.facts.ce, returnRoute := segIn.facts.returnRoute,
         sourceUnspecified := unspecifiedSource (tcpToAddr srcA) } : TcpProtoSpec.Arrival) = false)
    (hnotGroup : segIn.facts.broadcastDestination = false)
    (hloc_grp_false : (TcpLayerTopHandshakeArriveBase.netSwap (TcpLayerTopHandshakeArriveBase.netOf (.V4 src4 dst4))).localGroup = false)
    (hbelow_eq : tcpReadingWithSettle.below (downs h0) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn))
    (usableMss : ListenSynMssUsable 576#u32 (.V4 src4 dst4) row decoded)
    (htake_arr : ∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow),
      Tcp.take_with_mtu mem { s0 with device_mtu := 576#u32 } (.V4 src4 dst4) bytes syns ce now 576#u32 = ok (r, s') →
      (tcpTakes mem).arrive { s0 with device_mtu := 576#u32 } now (.Upward (.Transport proto dg)) = ok (.Done, s')) :
    ∃ (sMtu s2 : Tcp M Bf Rn Rw Ow) (eff : U64) (finalRow : conn.Conn Bf Rn) (ev : CallsEv Msg) (rx : Rx),
      let dynLog' := log0.map TcpDynamicMtuEv.settle ++ [.setDeviceMtu 576#u32, .settle (.base ev)]
      let l' := project (projectDynamicMtu dynLog')
      Tcp.set_device_mtu mem s0 576#u32 = ok sMtu ∧
      (tcpTakes mem).arrive sMtu now (.Upward (.Transport proto dg)) = ok (.Done, s2) ∧
      s2.device_mtu = 576#u32 ∧
      SlotSome mem s2 j0 row0 ∧
      row0.incarnation.agreed.receive_mss = 1460#u64 ∧
      SlotSome mem s2 at_ finalRow ∧
      slotRecordId at_ finalRow = slotRecordId at_ row ∧
      finalRow.incarnation.state = .SynReceived ∧
      finalRow.now = eff ∧
      rx.t = eff.val ∧
      finalRow.incarnation.agreed.receive_mss = 536#u64 ∧
      TcpEventMtuOpenRel mem laws config key cookieKey 1500#u32 s2 dynLog'
        (h0 ++ [.below (.Upward (.Transport proto dg))]) ∧
      eventMtuAt 1500#u32 dynLog' (toHostLog (project log0)).length = 576#u32 ∧
      (∀ i < (toHostLog (project log0)).length, eventMtuAt 1500#u32 dynLog' i = 1500#u32) ∧
      ∃ cs' incMtu' inc0 inc',
        MtuHostReads config.receive_bytes key cookieKey incMtu' (eventMtuAt 1500#u32 dynLog') (toHostLog l') cs' ∧
        MtuRowsInv mem laws config key incMtu' s2 cs' l' ∧
        MtuRecordsInv incMtu' laws s2 cs' ∧
        MtuNotBeforeInv incMtu' mem laws s2 cs' l' ∧
        MtuDueInv incMtu' mem laws s2 cs' l' ∧
        rowMtuOf incMtu' cs' (slotRecordId j0 row0) = 1500#u32 ∧
        rowMtuOf incMtu' cs' (slotRecordId at_ finalRow) = 576#u32 ∧
        RowMatchesInc 1500#u32 (bufLaw laws) (runsLaw laws) l' (slotRecordId j0 row0) row0 inc0 ∧
        RowMatchesInc 576#u32 (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ finalRow) finalRow inc' ∧
        ¬ ∃ fixedMtu : U32,
          RowMatchesInc fixedMtu (bufLaw laws) (runsLaw laws) l' (slotRecordId j0 row0) row0 inc0 ∧
          RowMatchesInc fixedMtu (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ finalRow) finalRow inc' := by
  let sMtu : Tcp M Bf Rn Rw Ow := { s0 with device_mtu := 576#u32 }
  have hset : Tcp.set_device_mtu mem s0 576#u32 = ok sMtu := tcp_set_device_mtu_eq.mpr rfl
  have rel1 := (TcpEventMtuOpenRel.of_fixed rel0).set_device_mtu validDeviceMtu_576 hset
  let dynLog1 := log0.map TcpDynamicMtuEv.settle ++ [.setDeviceMtu 576#u32]
  have heff576 : effectiveMtu 1500#u32 dynLog1 = 576#u32 := by
    simp [dynLog1, effectiveMtu_append, effectiveMtu_map_settle, effectiveMtu_setDeviceMtu]
  have hfind1 : Tcp.find_for mem sMtu (.V4 src4 dst4) decoded.fields.source_port decoded.fields.destination_port = ok (some at_) := by
    obtain ⟨n0, hn0, -⟩ := hslot
    exact (TcpLayerTopHandshakeSpecs.find_for_congr (s := s0) (s' := sMtu) laws.rows ⟨n0, hn0⟩ rfl (fun _ => rfl)
      (.V4 src4 dst4) decoded.fields.source_port decoded.fields.destination_port).trans hfind
  obtain ⟨eff, finalRow, s2, ev, rx, -, harr, hdev2, hslot2, hrid, hst2, hnow2, hrxt, hends_net, -, -,
      hrmss2, hother2, hrel2, hwit⟩ :=
    rel1.step_listen_syn_accept now proto dg srcA dstA (.V4 src4 dst4) bytes syns ce segIn
      decoded seg at_ row (by rw [heff576]; decide) (by simp [TcpEffect.V6Device])
      hnet_of hdec rfl hign hfind1 hslot hlis hrst hack hsyn hfin hrec_raw hseg_hdr
      hmss_oc hws_oc hts_oc hsp_oc hsegIn_bytes hsegIn_loc hsegIn_opts hsourceMatch hsegIn_ret
      hdisc_false hnotGroup hloc_grp_false hbelow_eq (by rw [heff576]; exact usableMss) htake_arr
  rw [heff576] at hdev2 hrmss2
  simp only [swapNet] at hends_net hrmss2
  rw [deviceMss_v4_576] at hrmss2
  have hslot0' : SlotSome mem s2 j0 row0 := (hother2 j0 row0 hj0_ne).mpr hslot0
  obtain ⟨cs0, hr0, hrows0, hrecs0, hnb0, hdue0⟩ := fixed_witness_to_mtu (newMtu := 576#u32) rel0
  obtain ⟨init, inc, inc', -, -, hr', hrows', hrecs', hnb', hdue', hrmtu_new, hrm_new, _⟩ :=
    hwit cs0 (fun _ _ => 1500#u32) hr0 hrows0 hrecs0 hnb0 hdue0
  have hdyn_eq : log0.map TcpDynamicMtuEv.settle ++ [.setDeviceMtu 576#u32, .settle (.base ev)] =
      dynLog1 ++ [.settle (.base ev)] := by simp [dynLog1]
  have hrow0_matched := ((hrows'.slot_wf j0 row0 hslot0').connected hft0).matched
  obtain ⟨inc0, -, hrm0_mtu, -⟩ := hrow0_matched
  have hrid_ne : slotRecordId j0 row0 ≠ slotRecordId at_ row := fun heq =>
    hj0_ne (congrArg fictionet_interface_streams.tcp.TcpName.row (tcpNameId_inj heq))
  let cs' : Nat → List (Inc Msg) := fun n =>
    if n = slotRecordId at_ row then init ++ [inc']
    else if n ∈ names (toHostLog (project (projectDynamicMtu dynLog1))) then cs0 n else []
  let incMtu' : Nat → Nat → U32 := fun n k =>
    if n = slotRecordId at_ row ∧ k = init.length then effectiveMtu 1500#u32 dynLog1 else 1500#u32
  have hrmtu0 : rowMtuOf incMtu' cs' (slotRecordId j0 row0) = 1500#u32 := by
    simp [rowMtuOf, incMtu', hrid_ne]
  have hrm0 : RowMatchesInc 1500#u32 (bufLaw laws) (runsLaw laws)
      (project (projectDynamicMtu (dynLog1 ++ [.settle (.base ev)]))) (slotRecordId j0 row0) row0 inc0 :=
    hrmtu0 ▸ hrm0_mtu
  have hrmtu_new' : rowMtuOf incMtu' cs' (slotRecordId at_ finalRow) = 576#u32 := by
    rw [hrid]; exact hrmtu_new.trans heff576
  have hrm_new' : RowMatchesInc 576#u32 (bufLaw laws) (runsLaw laws)
      (project (projectDynamicMtu (dynLog1 ++ [.settle (.base ev)]))) (slotRecordId at_ finalRow) finalRow inc' := by
    rw [hrid]; exact heff576 ▸ hrm_new
  have hmss0 : row0.incarnation.agreed.receive_mss = 1460#u64 := by
    have h1 := hrm0.receive_mss_ok hft0
    rw [hv40, deviceMss_v4_1500] at h1
    exact h1
  have hft2 : HasFourTuple finalRow.state := by
    show HasFourTuple finalRow.incarnation.state; rw [hst2]; trivial
  obtain ⟨hev_new, hev_old⟩ := eventMtuAt_after_setDeviceMtu_snoc 1500#u32 576#u32 log0 ev
  refine ⟨sMtu, s2, eff, finalRow, ev, rx, hset, harr, hdev2, hslot0', hmss0, hslot2, hrid,
    hst2, hnow2, hrxt, hrmss2, by simpa only [hdyn_eq] using hrel2, hev_new, hev_old,
    cs', incMtu', inc0, inc', ?_, ?_, hrecs', ?_, ?_, hrmtu0, hrmtu_new', ?_, ?_, ?_⟩
  · simpa only [hdyn_eq] using hr'
  · simpa only [hdyn_eq] using hrows'
  · simpa only [hdyn_eq] using hnb'
  · simpa only [hdyn_eq] using hdue'
  · simpa only [hdyn_eq] using hrm0
  · simpa only [hdyn_eq] using hrm_new'
  · exact fixed_mtu_coexistence_impossible hft0 hft2 hv40 hends_net hmss0 hrmss2

end MtuCoexistence

/-! ## Section 2: `LayerSyncStep`, outer `ChainInv`, and `sync_sockets_slow` replay -/

section EventMtuSyncReplay

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}

local notation "TcpState" => fictionet_layer_tcp.Tcp TM B G C O
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "DgUp" =>
  fictionet_interface_datagrams.Up (fictionet_interface_datagrams.Datagram (Slice U8))
    (fictionet_interface_datagrams.Errored (Slice U8))
local notation "DgUnreach" =>
  fictionet_interface_datagrams.PortUnreachable (fictionet_interface_datagrams.Datagram (Slice U8))
local notation "TcpNotice" =>
  fictionet_interface_streams.Notice fictionet_interface_streams.tcp.TcpRowReport
    fictionet_interface_streams.tcp.TcpError
local notation "IpSend" => fictionet_interface_datagrams.IpSend U32 Unit
local notation "SendRef" => fictionet_interface_datagrams.SendRefusal
local notation "TcpErr" => fictionet_interface_streams.tcp.TcpError

/-- Discharge the `setDeviceMtu` branch of `LayerSyncStep` on `DynamicTcpEventMtuInv`
for every `ValidDeviceMtu` update, preserving the ability to advance subsequent
ordinary TCP RFC events under the new MTU. -/
theorem dynamicTcpEventMtuInv_syncStep
    (tcpMem : memory.Memory TM B G C O) (laws : TcpStorageLaws tcpMem)
    (config : memory.Config) (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) :
    LayerSyncStep (runValidTcpSyncCall tcpMem)
      (DynamicTcpEventMtuInv tcpMem laws config key cookieKey) := by
  intro s s' h req inv run
  rcases req with ⟨⟨mtu⟩, hValid⟩
  obtain ⟨initMtu, dynLog, rel⟩ := inv
  exact ⟨initMtu, dynLog ++ [.setDeviceMtu mtu], rel.set_device_mtu hValid run⟩

/-- Plug `dynamicTcpEventMtuInv_syncStep` into `chain_outer_socket_sync_step`,
lifting any valid `Tcp.set_device_mtu` transition through `PairInv` and outer
`ChainInv` with unchanged boundary histories. -/
theorem chain_outer_tcp_event_mtu_sync_step
    {L B₀ Ab' Ab₂ Ur₂ Rq₂ Q₂ A₂ Q₄ X₄ QSync₂ KL K : Type}
    {tcpMem : memory.Memory TM B G C O} {laws : TcpStorageLaws tcpMem}
    {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
    {lo : layer.Takes L (fictionet_interface_frames.Wire (Slice U8)) DgUp
      fictionet_interface_frames.Device (layer.PairRefusal DgUp DgUnreach)
      IpSend fictionet_interface_frames.Device SendRef KL}
    {up : layer.Takes
      (layer.Pair TcpState B₀ DgUp TcpNotice DgUnreach TcpErr layer.NoUnit IpSend SendRef Unit
        Ab₂ Ur₂ Rq₂ IpSend SendRef K Rq₂)
      DgUp (layer.Either TcpNotice Ab₂) (layer.PairRefusal DgUp DgUnreach)
      (layer.Either TcpErr Ur₂) (layer.Either layer.NoUnit Rq₂) IpSend SendRef Ab'}
    {num : layer.Routed DgUp} {runSecond : B₀ → QSync₂ → Result B₀}
    {lowerInv : L → List (Ev (fictionet_interface_frames.Wire (Slice U8)) DgUp IpSend
      (layer.PairRefusal DgUp DgUnreach) fictionet_interface_frames.Device
      fictionet_interface_frames.Device Q₂ A₂ SendRef) → Prop}
    {I₄ : B₀ → List (Ev DgUp Ab₂ Rq₂ Ur₂ IpSend DgUnreach Q₄ X₄ SendRef) → Prop}
    {state : layer.Chain L
      (layer.Pair TcpState B₀ DgUp TcpNotice DgUnreach TcpErr layer.NoUnit IpSend SendRef Unit
        Ab₂ Ur₂ Rq₂ IpSend SendRef K Rq₂)
      (layer.Either layer.NoUnit Rq₂) IpSend SendRef}
    {t' : TcpState} {mtu : U32} {history}
    (inv : ChainInv lo up lowerInv
      (PairInv num (DynamicTcpEventMtuInv tcpMem laws config key cookieKey) I₄) state history)
    (secondStep : LayerSyncStep runSecond I₄)
    (hValid : ValidDeviceMtu mtu)
    (run : Tcp.set_device_mtu tcpMem state.upper.first mtu = ok t') :
    ChainInv lo up lowerInv
      (PairInv num (DynamicTcpEventMtuInv tcpMem laws config key cookieKey) I₄)
      { state with upper := { state.upper with first := t' } } history :=
  chain_outer_socket_sync_step
    (runFirst := runValidTcpSyncCall tcpMem) (runSecond := runSecond)
    inv (dynamicTcpEventMtuInv_syncStep tcpMem laws config key cookieKey) secondStep
    (.inl ⟨.setDeviceMtu mtu, hValid⟩ : Sum ValidTcpSyncCall QSync₂)
    ⟨t', run, rfl⟩

/-- `InterfaceOf.sync_sockets_slow` installs `s.cx.device_ip_mtu` via
`Tcp.set_device_mtu` while preserving `PollReach`, `PrefixLive`, and advancing
`TcpEventMtuOpenRel` on the intermediate `tMtu` state so subsequent active OPEN
and passive SYN accept events execute directly at `s.cx.device_ip_mtu`. -/
theorem sync_sockets_slow_tcp_event_mtu_reaches_and_live
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {laws : TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst}
    {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
    {deviceMtu initMtu : U32} {initial joined : Layers}
    {s : iface.InterfaceOf R MB} {ss ss' : Socks} {control : Control}
    {dynLog : List TcpDynamicMtuEv} {h : List LayerEvSettle}
    (tcpRows : RowsLawful
      tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (udpRows : RowsLawful
      udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    (prior : PollReach tcp udp (openPollSocketSyncApi tcp udp deviceMtu) initial joined)
    (related : Related s ss control joined)
    (live : PrefixLive tcp udp
      (PollReach tcp udp (openPollSocketSyncApi tcp udp deviceMtu) initial)
      s ss control joined)
    (rel : TcpEventMtuOpenRel tcp.fictionet_layer_tcpmemoryMemoryInst
      laws config key cookieKey initMtu ss.tcp.host dynLog h)
    (hValid : ValidDeviceMtu s.cx.device_ip_mtu)
    (run : iface.InterfaceOf.sync_sockets_slow tcp udp s ss = ok ss') :
    let j' := joinedView s ss' control
    PollReach tcp udp (openPollSocketSyncApi tcp udp deviceMtu) initial j' ∧
    PrefixLive tcp udp
      (PollReach tcp udp (openPollSocketSyncApi tcp udp deviceMtu) initial)
      s ss' control j' ∧
    ss'.tcp.host.device_mtu = s.cx.device_ip_mtu ∧
    ∃ tMtu,
      Tcp.set_device_mtu tcp.fictionet_layer_tcpmemoryMemoryInst ss.tcp.host s.cx.device_ip_mtu = ok tMtu ∧
      TcpEventMtuOpenRel tcp.fictionet_layer_tcpmemoryMemoryInst
        laws config key cookieKey initMtu tMtu
        (dynLog ++ [.setDeviceMtu s.cx.device_ip_mtu]) h := by
  obtain ⟨hReach, -, -, -, -, hLive'⟩ :=
    sync_sockets_slow_prefix_step udpRows prior related live run
  have hMtu := (sync_sockets_slow_tcp_mtu_frame tcpRows run).1
  obtain ⟨_, _, _, _, _, tMtu, steps⟩ := sync_sockets_slow_factor run
  exact ⟨hReach, hLive', hMtu, tMtu, steps.setDeviceMtu,
    rel.set_device_mtu hValid steps.setDeviceMtu⟩

/-- Compose `InterfaceOf.sync_sockets_slow`'s `Tcp.set_device_mtu` step directly
with a subsequent native active OPEN at `s.cx.device_ip_mtu` under `TcpEventMtuOpenRel`,
entering the new `SynSent` row's concrete MSS facts into the evolving history while
preserving every unaffected slot `j ≠ at_` verbatim. -/
theorem sync_sockets_slow_then_active_open_event_rel
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {laws : TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst}
    {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
    {initMtu : U32} {s : iface.InterfaceOf R MB} {ss ss' : Socks}
    {dynLog : List TcpDynamicMtuEv} {h : List LayerEvSettle}
    (rel : TcpEventMtuOpenRel tcp.fictionet_layer_tcpmemoryMemoryInst
      laws config key cookieKey initMtu ss.tcp.host dynLog h)
    (hValid : ValidDeviceMtu s.cx.device_ip_mtu)
    (run : iface.InterfaceOf.sync_sockets_slow tcp udp s ss = ok ss')
    (now : U64) (at_ : Usize)
    (la : addresses.Address) (lp : U16)
    (ra : addresses.Address) (rp : U16)
    (data : Slice U8) (net : fictionet_proto_tcp.segment.Network) (row : conn.Conn B G)
    (hnet : network_of la ra = ok (some net))
    (hv6 : TcpEffect.V6Device net s.cx.device_ip_mtu)
    (hpos : 0 < (TcpEffect.deviceMss net s.cx.device_ip_mtu).val)
    (hslot : SlotSome tcp.fictionet_layer_tcpmemoryMemoryInst ss.tcp.host at_ row)
    (hcl : row.state = .Closed)
    (hrst : row.reset = conn.Reset.None)
    (hgen : ss.tcp.host.generation ≠ core.num.U64.MAX)
    (hrep0 : row.reports.pending = false)
    (hconf : Tcp.connect_conflicts tcp.fictionet_layer_tcpmemoryMemoryInst ss.tcp.host at_
      { network := net, local_port := lp, remote_port := rp } = ok false)
    (href : user.Conn.open_active_refusal row { network := net, local_port := lp, remote_port := rp } = ok none)
    (howed : Tcp.owed_matches_ends tcp.fictionet_layer_tcpmemoryMemoryInst ss.tcp.host
      { network := net, local_port := lp, remote_port := rp } = ok false) :
    ∃ (tMtu tNext : TcpState) (g : U64) (row' : conn.Conn B G) (ev : CallsEv Msg),
      Tcp.set_device_mtu tcp.fictionet_layer_tcpmemoryMemoryInst ss.tcp.host s.cx.device_ip_mtu = ok tMtu ∧
      Tcp.host_call tcp.fictionet_layer_tcpmemoryMemoryInst tMtu now (.OpenActive at_ la lp ra rp) =
        ok (.Named { row := at_, generation := g }, tNext) ∧
      tNext.device_mtu = s.cx.device_ip_mtu ∧
      SlotSome tcp.fictionet_layer_tcpmemoryMemoryInst tNext at_ row' ∧
      row'.incarnation.state = .SynSent ∧
      row'.incarnation.agreed.receive_mss = TcpEffect.deviceMss net s.cx.device_ip_mtu ∧
      row'.incarnation.agreed.send_mss =
        TcpEffect.lesser (TcpEffect.defaultSendMss net) (TcpEffect.deviceMss net s.cx.device_ip_mtu) ∧
      row'.incarnation.congestion.mss = row'.incarnation.agreed.send_mss ∧
      row'.incarnation.send_cold.path_mss = seq.FAR ∧
      (∀ j rj, j ≠ at_ →
        (SlotSome tcp.fictionet_layer_tcpmemoryMemoryInst tNext j rj ↔
          SlotSome tcp.fictionet_layer_tcpmemoryMemoryInst ss.tcp.host j rj)) ∧
      TcpEventMtuOpenRel tcp.fictionet_layer_tcpmemoryMemoryInst
        laws config key cookieKey initMtu tNext
        (dynLog ++ [.setDeviceMtu s.cx.device_ip_mtu, .settle (.base ev)])
        (h ++ [.above (.call (.inl (.OpenActive at_ la lp ra rp, data))),
               .up (.answer (.inl (.Named { row := at_, generation := g }, [])))]) := by
  obtain ⟨_, _, _, _, _, tMtu, steps⟩ := sync_sockets_slow_factor run
  have htMtu_eq : tMtu = { ss.tcp.host with device_mtu := s.cx.device_ip_mtu } :=
    tcp_set_device_mtu_eq.mp steps.setDeviceMtu
  have rel1 := rel.set_device_mtu hValid steps.setDeviceMtu
  have heff : effectiveMtu initMtu (dynLog ++ [.setDeviceMtu s.cx.device_ip_mtu]) = s.cx.device_ip_mtu := by
    rw [effectiveMtu_append, effectiveMtu_setDeviceMtu]
  have hslot1 : SlotSome tcp.fictionet_layer_tcpmemoryMemoryInst tMtu at_ row :=
    (tcp_set_device_mtu_slotSome_iff steps.setDeviceMtu at_ row).mpr hslot
  have hgen1 : tMtu.generation ≠ core.num.U64.MAX := by rw [htMtu_eq]; exact hgen
  have hconf1 : Tcp.connect_conflicts tcp.fictionet_layer_tcpmemoryMemoryInst tMtu at_
      { network := net, local_port := lp, remote_port := rp } = ok false := by
    rw [htMtu_eq]; simpa [TcpEffect.Tcp.connect_conflicts_eq] using hconf
  have howed1 : Tcp.owed_matches_ends tcp.fictionet_layer_tcpmemoryMemoryInst tMtu
      { network := net, local_port := lp, remote_port := rp } = ok false := by
    rw [htMtu_eq]; simpa [TcpEffect.Tcp.owed_matches_ends_eq] using howed
  obtain ⟨g, row', tNext, ev, hcall, hdev', hslot', hst', -, hrmss', hsmss', hcg', hpath',
      hother', hrel', -⟩ :=
    rel1.step_open_active now at_ la lp ra rp data net row hnet
      (by rw [heff]; exact hv6) (by rw [heff]; exact hpos)
      hslot1 hcl hrst hgen1 hrep0 hconf1 href howed1
  rw [heff] at hdev' hrmss' hsmss'
  refine ⟨tMtu, tNext, g, row', ev, steps.setDeviceMtu, hcall, hdev', hslot', hst',
    hrmss', hsmss', hcg', hpath', fun j rj hne =>
      (hother' j rj hne).trans (tcp_set_device_mtu_slotSome_iff steps.setDeviceMtu j rj),
    by simpa [List.append_assoc] using hrel'⟩

end EventMtuSyncReplay

#print axioms fixed_mtu_coexistence_impossible
#print axioms active_open_after_1500_to_576_witness
#print axioms passive_syn_accept_after_1500_to_576_witness
#print axioms dynamicTcpEventMtuInv_syncStep
#print axioms chain_outer_tcp_event_mtu_sync_step
#print axioms sync_sockets_slow_tcp_event_mtu_reaches_and_live
#print axioms sync_sockets_slow_then_active_open_event_rel

end StackGlue.Poll
