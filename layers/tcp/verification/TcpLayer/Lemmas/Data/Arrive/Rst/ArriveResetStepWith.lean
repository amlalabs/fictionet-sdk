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
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.ClockFrame
import TcpLayer.Lemmas.Data.Align.AckDeadlinesAndFreshOfRecoverable
import TcpLayer.Lemmas.Data.Arrive.RfcCore.NonProcess
import TcpLayer.Lemmas.Data.Arrive.RfcCore.Traces
import TcpLayer.Lemmas.Data.Arrive.Rst.NoPendingEndpointObligationsSnocResetReport
import TcpLayer.Lemmas.Data.Arrive.Text.ArriveResetSyncRttSpec
import TcpLayer.Lemmas.Data.Kept.OnTimeSnocHostRefused
import TcpLayer.Lemmas.Data.RelOnTime
import TcpLayer.Lemmas.Data.Rfc.HostRx.HostReadsSnocConnReceived
import TcpLayer.Lemmas.Data.Rfc.React.HostReadsSnocConnNonWireReact
import TcpLayer.Lemmas.Data.Rfc.React.Trace.EndpointTraceUntimedSnocNonWireReact
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Data.Rfc.Rx.ValidTraceUntimedSnocReceived
import TcpLayer.Lemmas.Recoverable.Ports
import TcpLayer.Lemmas.Recoverable.Recoverable
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Inv.TopInv.RowsInvKeep

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopDataKept
open TcpLayerTopDataRelOnTime
open TcpLayerTopDataRfc TcpLayerTopDataRfcRx TcpLayerTopDataRfcHostRx
open TcpLayerTopDataRfcReact TcpLayerTopDataRfcReactTrace
open TcpLayerTopDataArriveRfcCore

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataArriveRst

open TcpLayerArrive (ok_inj le32_nat lt32_nat ofNat32)

/-! ## Master `TcpTopRel` + `At` + `OnTime` theorem for accepted in-order RST -/

variable {M Bf Rn Rw Ow : Type}

theorem arrive_reset_step_with
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {b : Bl}
    {at_ : Usize} {row row' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg}
    {x : Rx} {m : RecvMore} {rep : Report} {crep : conn.CloseReport}
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hft : HasFourTuple row.state)
    (hnot_tw : row.state ≠ .TimeWait)
    (hph_ne : phase inc.agreed inc.proto ≠ .start)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hrst : x.d.action = .reset)
    (hxt : x.t = (tcpHostForm config.receive_bytes key).clock l now)
    (hb : tcpReading.below (downs h) (.record b) =
      .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (x.input m)))
    (hfits : x.seg.header.dstPort = inc.pair.localSocket.port ∧
      x.seg.header.srcPort = inc.pair.remoteSocket.port ∧
      m.localAddress = inc.pair.localSocket.address)
    (hretRoute : x.arrival.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (hdispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair x.arrival (.tcb inc.pair))
    (hchallenge : ChallengeArrivalOk (tcpLocalConfigOf config.receive_bytes key)
      tcpEndpointConfig inc.agreed (entries inc.log) x)
    (hrecv : ∀ net, network inc.pair = some net →
      RecvOk net (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto x)
    -- Host-state update on `s'`:
    (hs'_clk : s'.clock.val = max (callTime now) s.clock.val)
    (hs'_owed : s'.owed = s.owed)
    (hs'_start : s'.owed_start = s.owed_start)
    (hs'_len : s'.owed_len = s.owed_len)
    (hs'_key : s'.key = s.key)
    (hs'_turn : s'.turn = s.turn)
    (hs'_rep : s'.reports_owed = true)
    (hs'_adv : s'.advice_owed = s.advice_owed)
    (hs'_dm : s'.deferred_mask = s.deferred_mask)
    (hs'_da : s'.deferred_at = s.deferred_at)
    (hs'_cnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (hs'_other : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j)
    (hs'_at : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows at_ = ok (some row'))
    -- Row-field postconditions on `row'` from `arrive.Conn.reset`:
    (hstate : row'.state = .Closed)
    (hgen : row'.generation = row.generation)
    (howes : row'.owes = false)
    (hreset : row'.reset = row.reset)
    (hadv_row : s.advice_owed = false → row'.retrans.negative_advice_owed = false)
    (hretrans_lim : row'.retrans.r2_syn_ms = row.retrans.r2_syn_ms)
    (htimers : row'.timers = conn.Timers.NONE)
    (hut_at : row'.user_timeout_at = seq.FAR)
    (hka_at : row'.keep_alive_at = seq.FAR)
    (hka_owed : row'.keep_alive_owed = conn.KeepAlive.No)
    (hrtt_cfg : row'.rtt_config = row.rtt_config)
    (hut_ms : row'.user_timeout_ms = row.user_timeout_ms)
    (hka_ms : row'.keep_alive_ms = row.keep_alive_ms)
    (hidle : row'.idle = row.idle)
    (hack_delay : row'.ack_delay_ms = row.ack_delay_ms)
    (hchal : row'.challenge.count.val ≤ row'.settings.challenge_limit.val)
    (hreopen_tw : row'.tw_at_far = false)
    (hcrep : (crep = .Aborted ∧ rep = .aborted) ∨ (crep = .Refused ∧ rep = .refused))
    (hrep_ph : rep = resetReport inc.agreed inc.proto)
    (hreports : row'.reports = { row.reports with close := crep, pending := true })
    (hrx_edge : row'.recv.edge = row.recv.edge)
    (hrx_next : row'.recv.next = row.recv.next)
    (hrx_wf : RingWf (bufLaw laws) row'.recv_buffer)
    (htx_wf : RingWf (bufLaw laws) row'.send_buffer)
    (hrx_st : row'.recv_buffer.storage = row.recv_buffer.storage)
    (htx_st : row'.send_buffer.storage = row.send_buffer.storage)
    (hearly_rows : row'.early.rows = row.early.rows)
    (hsacked_rows : row'.sacked.rows = row.sacked.rows)
    (hearly_len : row'.early.len = 0#usize)
    (hsacked_len : row'.sacked.len = 0#usize)
    (hdef0 : (row'.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0)
    (hcold' : ColdMaskSound row')
    (hnow' : row'.now.val ≤ s'.clock.val)
    (hs'_gen : s'.generation = s.generation := by first | rfl | assumption) :
    let r := tcpHostForm config.receive_bytes key
    let t := r.clock l now
    let nm := slotRecordId at_ row
    let ev1 : CallsEv Msg := .host (.conn nm ⟨some inc.pair, none, .entry (.received x m)⟩)
    let ev2 : CallsEv Msg := .queueReport nm t rep
    (TcpTopRel mem laws config key s' (l ++ [ev1, ev2]) (h ++ [.below b]) ∧
      r.At t [ev1, ev2] ∧ OnTime r l [ev1, ev2] t t) ∧
    ∃ cs', HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
        (toHostLog (l ++ [ev1, ev2])) cs' ∧
      RowsInv mem laws config key s' cs' (l ++ [ev1, ev2]) ∧
      NotBeforeInv mem laws s' cs' (l ++ [ev1, ev2]) ∧
      DueInv mem laws s' cs' (l ++ [ev1, ev2]) ∧
      ∀ n, n ≠ nm → cs' n = cs n := by
  intro r t nm ev1 ev2
  have hrep_or : rep = .aborted ∨ rep = .refused := by
    rcases hcrep with ⟨-, h⟩ | ⟨-, h⟩
    · exact Or.inl h
    · exact Or.inr h
  have hne : x.d.action ≠ .process := by rw [hrst]; decide
  have hnc : crossingSynAck inc.proto x = false := crossingSynAck_false_of_reset inc.proto x hrst
  have hne_cl : row.state ≠ .Closed := fun hcl => by rw [hcl] at hft; exact False.elim hft
  have hclk := hrel.clock_inv
  have hq_inv := hrel.host_queue
  have ht_val : t = max (callTime now) s.clock.val := by
    show (tcpHostForm config.receive_bytes key).clock l now = max (callTime now) s.clock.val
    unfold tcpHostForm HostCalls.form; dsimp only [Rfc.clock]
    have hlat : (tcpHostForm config.receive_bytes key).latest l = s.clock.val := hclk.clock_eq.symm
    change max (callTime now) ((tcpHostForm config.receive_bytes key).latest l) = max (callTime now) s.clock.val
    rw [hlat]
  have hle_l : r.latest l ≤ t := latest_le_clock l now
  have hnow_le_t : s.clock.val ≤ t := by rw [ht_val]; omega
  have hslot_at' : SlotSome mem s' at_ row' := by
    obtain ⟨n, hn, hlt, _⟩ := hslot; exact ⟨n, by rw [hs'_cnt]; exact hn, hlt, hs'_at⟩
  have hslot_rel : ∀ i r0, SlotSome mem s' i r0 → (i = at_ ∧ r0 = row') ∨ (i ≠ at_ ∧ SlotSome mem s i r0) := by
    intro i r0 ⟨n, hn, hlt, hr⟩
    by_cases hi : i = at_
    · subst hi; rw [hs'_at] at hr; exact Or.inl ⟨rfl, (Option.some.inj (ok_inj hr)).symm⟩
    · rw [hs'_other i hi] at hr; exact Or.inr ⟨hi, n, by rw [← hs'_cnt]; exact hn, hlt, hr⟩
  have hslot_fwd : ∀ i r0, SlotSome mem s i r0 → (i = at_ ∧ r0 = row) ∨ (i ≠ at_ ∧ SlotSome mem s' i r0) := by
    intro i r0 ⟨n, hn, hlt, hr⟩
    by_cases hi : i = at_
    · subst hi; obtain ⟨_, _, _, hr0⟩ := hslot; rw [hr0] at hr
      exact Or.inl ⟨rfl, (Option.some.inj (ok_inj hr)).symm⟩
    · exact Or.inr ⟨hi, n, by rw [hs'_cnt]; exact hn, hlt, by rw [hs'_other i hi]; exact hr⟩
  have hrec_id' : slotRecordId at_ row' = nm := by simp only [nm, slotRecordId, hgen]
  have hother_id_ne : ∀ i (r0 : conn.Conn Bf Rn), i ≠ at_ → slotRecordId i r0 ≠ nm := by
    intro i r0 hi heq
    have h1 : ({ row := i, generation := r0.generation } : fictionet_interface_streams.tcp.TcpName) =
        { row := at_, generation := row.generation } := tcpNameId_inj heq
    exact hi (congrArg fictionet_interface_streams.tcp.TcpName.row h1)
  have hflt_at : (sndState inc.agreed inc.proto).iss.isSome = true →
      ((sndState inc.agreed inc.proto).nxt - (sndState inc.agreed inc.proto).una).toNat ≤ 2147483648 := by
    intro hiss_some
    have hwf0 := (hRows.slot_wf at_ row hslot).connected hft
    have hiss_le : row.send.iss.val ≤ row.send.una.val := hwf0.iss_le_una
    have huna_le : row.send.una.val ≤ row.send.max.val := Nat.le_trans hwf0.una_le_next hwf0.next_le_max
    have hmax_le : row.send.max.val - row.send.una.val ≤ 1073741826 := span_of_room hwf0.send_room
    by_cases hlt : row.send.iss.val < row.send.max.val
    · have hs := hmatch0.snd_sync hft hlt
      rw [hs.2.1, hs.2.2.1, UInt32.toNat_sub]
      simp only [ofNat32, Nat.reducePow]
      omega
    · have heq_im : row.send.max.val = row.send.iss.val := by omega
      have hnil := (hmatch0.unsent_syn_no_syns hft heq_im).1
      have hnone := sndState_iss_none_of_ourSyns_nil_rst inc.agreed inc.proto hnil
      rw [hnone] at hiss_some; cases hiss_some
  -- Intermediate & final incarnations:
  let inc1 : Inc Msg := { inc with own := inc.own ++ [.entry (.received x m)] }
  let inc2 : Inc Msg := { inc1 with own := inc1.own ++ [.entry (.report t rep)] }
  let cs1 : Nat → List (Inc Msg) := fun n => if n = nm then init ++ [inc1] else cs n
  let cs2 : Nat → List (Inc Msg) := fun n => if n = nm then init ++ [inc2] else cs1 n
  have hcs2_eq : ∀ n, cs2 n = if n = nm then init ++ [inc2] else cs n := by
    intro n; by_cases hn : n = nm <;> simp [cs2, cs1, hn]
  have hent1 : entries inc1.log = entries inc.log ++ [.received x m] := by
    show entries (inc.carried ++ (inc.own ++ [.entry (.received x m)])) =
      entries (inc.carried ++ inc.own) ++ [.received x m]
    rw [← List.append_assoc, entries_snoc_entry]
  have hent2 : entries inc2.log = entries inc.log ++ [.received x m, .report t rep] := by
    show entries (inc.carried ++ ((inc.own ++ [.entry (.received x m)]) ++ [.entry (.report t rep)])) = _
    rw [← List.append_assoc, entries_snoc_entry, ← List.append_assoc, entries_snoc_entry, List.append_assoc]
    rfl
  have hproto1 : inc1.proto = inc.proto ++ [.received x] := by
    show proj (entries inc1.log) = proj (entries inc.log) ++ [.received x]
    rw [hent1, proj_snoc_received]
  have hproto2 : inc2.proto = inc.proto ++ [.received x] := by
    show proj (entries inc2.log) = _
    have : entries inc2.log = (entries inc.log ++ [.received x m]) ++ [.report t rep] := by
      rw [hent2]; simp
    rw [this, proj_snoc_report, proj_snoc_received]; rfl
  have hend2 : ended inc2.proto = true := by rw [hproto2]; exact ended_snoc_reset inc.proto x hrst
  -- 1. `inc1.Ok` and `inc2.Ok`:
  have hinc_mem : inc ∈ cs nm := by rw [hcs_nm]; simp
  have hrec_nm := hR.1 nm hmatch0.in_names
  have hinc_ok0 : inc.Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig :=
    hrec_nm.2.2.2.2.2.2.2.2 inc hinc_mem
  obtain ⟨net, hnet, hown_ok, htr0⟩ := hinc_ok0
  have htime_tr0 : ∀ y ∈ entries inc.log, y.time ≤ x.t := by
    intro y hy
    have h1' := inc_entries_time_le_of_host_le hR hclk.host_time_le hmatch0.in_names inc hinc_mem y hy
    rw [hxt]; exact Nat.le_trans h1' hnow_le_t
  have htr1 : EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net 0 tcpEndpointConfig
      inc.agreed (entries inc.log ++ [.received x m]) inc.start.isReopened := by
    have hvalid0 : ValidTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net 0 inc.agreed inc.proto :=
      htr0.2.2.2.2.1
    have htime_p : ∀ last0, inc.proto.getLast? = some last0 → last0.time ≤ x.t := by
      intro last0 hl0
      have h1' := inc_proto_time_le_of_host_le hR hclk.host_time_le hmatch0.in_names inc hinc_mem last0
        (List.mem_of_getLast? hl0)
      rw [hxt]; exact Nat.le_trans h1' hnow_le_t
    have hports' : ConnectionPortsOk (inc.proto ++ [.received x]) := by
      have hp_mem := TcpLayerTopRecoverable.hostReads_entries_ports_localAddr hR hmatch0.in_names inc hinc_mem
      unfold ConnectionPortsOk; dsimp only
      have hall : ∀ q ∈ (inc.proto ++ [Event.received x]).filterMap (fun (e : Event) => match e with
          | .sent s0 => some (s0.seg.header.srcPort, s0.seg.header.dstPort)
          | .received r0 => some (r0.seg.header.dstPort, r0.seg.header.srcPort)
          | _ => none), q = (inc.pair.localSocket.port, inc.pair.remoteSocket.port) := by
        intro q hq
        obtain ⟨e, he, hfe⟩ := List.mem_filterMap.mp hq
        rcases List.mem_append.mp he with he | he
        · obtain ⟨en, hen, hev⟩ := List.mem_filterMap.mp he
          cases en with
          | sent s0 n0 =>
            simp [Entry.event?] at hev; subst hev
            simp only [Option.some.injEq] at hfe
            have h1 := hp_mem.1 s0 n0 hen; rw [← hfe, h1.1, h1.2.1]
          | received r0 m0 =>
            simp [Entry.event?] at hev; subst hev
            simp only [Option.some.injEq] at hfe
            have h1 := hp_mem.2 r0 m0 hen; rw [← hfe, h1.1, h1.2.1]
          | wire w =>
            simp [Entry.event?] at hev; subst hev
            have hsh := htr0.1 (.wire w) hen
            cases w <;> simp at hsh hfe
          | user _ uc =>
            cases uc <;> simp [Entry.event?] at hev
            subst hev; simp at hfe
          | _ => simp [Entry.event?] at hev
        · simp only [List.mem_singleton] at he; subst he
          simp only [Option.some.injEq] at hfe
          rw [← hfe, hfits.1, hfits.2.1]
      intro a ha b hb; rw [hall a ha, hall b hb]
    have hss := hmatch0.state_sync hft
    have hntw_p : timeWait inc.agreed inc.proto = false := by
      rw [hss.1]; cases hs : row.state <;> first | exact absurd hs hnot_tw | rfl
    have hnla_p : lastAck inc.agreed inc.proto = true → ourFinAcked inc.agreed inc.proto = false := by
      rw [hss.2.2.1, hss.2.2.2]; cases hs : row.state <;> simp
    have hvalid' := validTraceUntimed_snoc_nonProcess_open hvalid0 hmatch0.not_ended
      hmatch0.not_awaiting_rst hmatch0.not_pending_abort hnla_p hntw_p
      hports' rfl htime_p hne hnc (hrecv net hnet)
    have hloc_net : m.localAddress = net.localAddress := by
      rw [hfits.2.2]
      unfold network at hnet
      cases hla : inc.pair.localSocket.address <;> cases hra : inc.pair.remoteSocket.address <;>
        simp [hla, hra] at hnet
      · subst hnet; rfl
      · subst hnet; rfl
    exact endpointTraceUntimed_snoc_nonProcess_open htr0 hmatch0.no_pending_obl
      hmatch0.not_ended hntw_p hchallenge hph_ne htime_tr0 hvalid' hloc_net hretRoute hmatch0.no_abort_call hne hflt_at
  have hinc1_ok : inc1.Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig := by
    refine ⟨net, hnet, fun e0 he0 => ?_, by rw [show entries inc1.toConn.log = entries inc.log ++ [.received x m] from hent1]; exact htr1⟩
    simp only [inc1, List.mem_append, List.mem_singleton] at he0
    rcases he0 with he0 | rfl
    · exact hown_ok e0 he0
    · trivial
  have htr2 : EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net 0 tcpEndpointConfig
      inc.agreed ((entries inc.log ++ [.received x m]) ++ [.report t rep]) inc.start.isReopened := by
    refine endpointTraceUntimed_snoc_nonWireReact (Or.inr (Or.inr ⟨t, rep, rfl⟩)) htr1
      (fun y hy => by
        rcases List.mem_append.mp hy with hy | hy
        · have := htime_tr0 y hy; rw [hxt] at this; exact this
        · simp only [List.mem_singleton] at hy; subst hy
          simp only [Entry.time, hxt]; exact Nat.le_refl t)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · -- hclose_tail
      intro i hi_end
      have hi_eq : i = (entries inc.log).length := by simp at hi_end; omega
      subst hi_eq
      refine ⟨fun _ _ _ _ => ⟨t, ?_⟩, fun t0 c0 hi _ => by simp at hi⟩
      rw [hrep_ph, List.take_left]; rfl
    · -- hicmp_tail
      intro i _ _ hi_end hi; have : i = (entries inc.log).length := by simp at hi_end; omega
      subst this; simp at hi
    · -- hr2_tail
      intro i _ hi_end hi; have : i = (entries inc.log).length := by simp at hi_end; omega
      subst this; simp at hi
    · -- hcloseCall_tail
      intro i tu hi hlive hph
      have hlt : i < (entries inc.log).length :=
        (lt_length_of_getElem?_snoc_ne hi (by intro h; cases h)).1
      rw [getElem?_snoc_lt hlt] at hi
      rw [take_snoc_of_le (Nat.le_of_lt hlt)] at hlive hph ⊢
      obtain ⟨ha, hb⟩ := hmatch0.no_pending_obl.2.2.2.2.1 i tu hi hlive hph
      exact ⟨by simp; omega, fun hq => by have := hb hq; simp; omega⟩
    · -- huserTo_tail
      intro i tu hi hut
      have hlt : i < (entries inc.log).length :=
        (lt_length_of_getElem?_snoc_ne hi (by intro h; cases h)).1
      rw [getElem?_snoc_lt hlt] at hi
      rw [take_snoc_of_le (Nat.le_of_lt hlt)] at hut
      have := hmatch0.no_pending_obl.2.2.2.2.2.2.2.2.2.2.1 i tu hi hut; simp; omega
    · -- huserTo_close_tail
      intro i _ hi_end hi; have : i = (entries inc.log).length := by simp at hi_end; omega
      subst this; simp at hi
    · intro _ _ h; cases h
    · intro _ _ h; cases h
    · intro _ _ h; cases h
    · intro _ _ h; cases h
    · intro _ _ h; cases h
    · intro _ _ _ _ h
      injection h with _ h
      rcases hrep_or with h' | h' <;> rw [h'] at h <;> cases h
    · -- hrep_sound
      intro t0 r0 hrep_eq
      injection hrep_eq with ht0 hr0; subst hr0
      have hresp : inResponse (entries inc.log ++ [Entry.received x m] ++ [Entry.report t rep])
          (entries inc.log).length (entries inc.log ++ [Entry.received x m]).length = true := by
        have hlen : (entries inc.log ++ [Entry.received x m]).length = (entries inc.log).length + 1 := by simp
        rw [hlen]
        exact TcpProtoSpec.inResponse_next _ _
      rcases hcrep with ⟨-, hr⟩ | ⟨-, hr⟩ <;> rw [hr] at hresp ⊢
      · exact Or.inl ⟨(entries inc.log).length, x, m, hresp, by simp, hrst⟩
      · refine ⟨(entries inc.log).length, x, m, hresp, by simp, hrst, ?_⟩
        rw [List.take_left]
        have hph := hrep_ph
        rw [hr] at hph
        unfold resetReport at hph
        split at hph
        · assumption
        · cases hph
  have hinc2_ok : inc2.Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig := by
    refine ⟨net, hnet, fun e0 he0 => ?_, ?_⟩
    · simp only [inc2, inc1, List.mem_append, List.mem_singleton] at he0
      rcases he0 with (he0 | rfl) | rfl
      · exact hown_ok e0 he0
      · trivial
      · trivial
    · show EndpointTraceUntimed _ _ _ _ _ inc.agreed (entries inc2.log) inc.start.isReopened
      have : entries inc2.log = (entries inc.log ++ [.received x m]) ++ [.report t rep] := by
        rw [hent2]; simp
      rw [this]; exact htr2
  -- 2. `HostReads` across `ev1` then `ev2`:
  have hreop1 : IncReopens (tcpLocalConfigOf config.receive_bytes) key 0 (init ++ [inc1]) :=
    incReopens_snoc_last_reset
      (by rw [← hcs_nm]; exact hrec_nm.2.2.2.1)
      (by rw [← hcs_nm]; exact hrec_nm.2.1)
      (by rw [← hcs_nm]; exact hrec_nm.2.2.1)
      hrst
      (fun net' hnet' => by
        rw [hnet] at hnet'; obtain rfl := Option.some.inj hnet'
        have h := htr1.2.2.2.2.1
        rw [proj_snoc_received] at h; exact h)
      (fun prev hprev e0 he0 => by
        have hmem_p : prev ∈ cs nm := by rw [hcs_nm]; exact List.mem_append_left _ hprev
        have h1' := inc_proto_time_le_of_host_le hR hclk.host_time_le hmatch0.in_names prev hmem_p e0
          (List.mem_of_getLast? he0)
        rw [hxt]; exact Nat.le_trans h1' hnow_le_t)
  have hR1 : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog l ++ [.conn nm ⟨some inc.pair, none, .entry (.received x m)⟩]) cs1 :=
    hostReads_snoc_conn_received hR hmatch0.in_names hcs_nm hmatch0.not_ended hph_ne
      (fun ev0 hev0 te hte => Nat.le_trans (hclk.host_time_le ev0 hev0 te hte) (by rw [hxt]; exact hnow_le_t))
      hinc1_ok hfits ⟨by rw [hrst]; decide, by rw [hrst]; decide⟩ hreop1 hdispatch
  have hR2 : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ [ev1, ev2])) cs2 := by
    have hlog_eq : toHostLog (l ++ [ev1, ev2]) =
        (toHostLog l ++ [.conn nm ⟨some inc.pair, none, .entry (.received x m)⟩]) ++
        [.conn nm ⟨none, none, .entry (.report t rep)⟩] := by
      rw [toHostLog_append]; simp [ev1, ev2, toHostLog, List.append_assoc]
    rw [hlog_eq]
    refine hostReads_snoc_conn_nonWireReact (nm := nm) (init := init) (last := inc1)
      (Or.inr (Or.inr ⟨t, rep, rfl⟩)) hR1
      (by rw [names_append]; exact List.mem_append_left _ hmatch0.in_names)
      (by simp [cs1]) ?_ hinc2_ok ?_
    · intro ev0 hev0 te hte
      rcases List.mem_append.mp hev0 with hev0 | hev0
      · exact Nat.le_trans (hclk.host_time_le ev0 hev0 te hte) hnow_le_t
      · simp only [List.mem_singleton] at hev0; subst hev0
        simp only [HostEv.time, Ev.time, Entry.time, Option.some.injEq] at hte
        rw [← hte, hxt]; exact Nat.le_refl _
    · show nextStart inc1.toConn ≠ .listen
      unfold nextStart
      rw [show inc1.toConn.proto = inc.proto ++ [.received x] from hproto1, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
      simp [hrst]
  -- 3. `ClockInv`:
  have hev1_time : ev1.time = some t := by
    simp only [ev1, CallsEv.time, HostEv.time, Ev.time, Entry.time, hxt]; rfl
  have hev2_time : ev2.time = some t := rfl
  have hlat1 : r.latest (l ++ [ev1]) = t := latest_snoc_at hle_l hev1_time
  have hlat2 : r.latest (l ++ [ev1, ev2]) = t := by
    have : l ++ [ev1, ev2] = (l ++ [ev1]) ++ [ev2] := by simp
    rw [this]; exact latest_snoc_at (by rw [hlat1]) hev2_time
  have hnd1 : NonDecreasing (l ++ [ev1]) := by
    refine nonDecreasing_snoc (t := t) hclk.non_decreasing
      (fun e0 he0 te hte => time_le_clock_of_mem (receiveBytes := config.receive_bytes) (key := key) now he0 hte) ?_
    intro te hte
    simp only [ev1, CallsEv.time, HostEv.time, Ev.time, Entry.time, Option.some.injEq] at hte
    exact hte.symm.trans hxt
  have hnd2 : NonDecreasing (l ++ [ev1, ev2]) := by
    have : l ++ [ev1, ev2] = (l ++ [ev1]) ++ [ev2] := by simp
    rw [this]
    refine nonDecreasing_snoc (t := t) hnd1 ?_ (fun te hte => by
      simp only [ev2, CallsEv.time, Option.some.injEq] at hte; exact hte.symm)
    intro e0 he0 te hte
    rcases List.mem_append.mp he0 with he0 | he0
    · exact time_le_clock_of_mem (receiveBytes := config.receive_bytes) (key := key) now he0 hte
    · simp only [List.mem_singleton] at he0; subst he0
      rw [hev1_time, Option.some.injEq] at hte; omega
  have hclk' : ClockInv mem laws config.receive_bytes key s' (l ++ [ev1, ev2]) := by
    refine hclk.frame [.log, .clock, .rows] ?_ ?_
    · clock_same
      case clockLe => rw [hs'_clk]; omega
    · clock_rest
      case clock_lt_far => rw [hs'_clk]; exact hclk.call_max_lt_far now
      case non_decreasing => exact hnd2
      case clock_eq => rw [hs'_clk, hlat2, ht_val]
      case host_time_le =>
        intro e0 he0 ta hta
        rw [toHostLog_append, List.mem_append] at he0
        rcases he0 with he0 | he0
        · exact Nat.le_trans (hclk.host_time_le e0 he0 ta hta) (by rw [hs'_clk]; omega)
        · simp only [ev1, ev2, toHostLog, List.mem_cons, List.not_mem_nil, or_false] at he0
          rcases he0 with rfl | rfl
          · simp only [HostEv.time, Ev.time, Entry.time, Option.some.injEq] at hta
            rw [← hta, hxt]; change t ≤ s'.clock.val; rw [ht_val, hs'_clk]
          · simp only [HostEv.time, Ev.time, Entry.time, Option.some.injEq] at hta
            rw [← hta, ht_val, hs'_clk]
      case row_now_le =>
        intro i r0 hs'
        rcases hslot_rel i r0 hs' with ⟨hi_eq, hr_eq⟩ | ⟨_, hs⟩
        · subst i; subst r0; exact hnow'
        · exact Nat.le_trans (hclk.row_now_le i r0 hs) (by rw [hs'_clk]; omega)
      case row_ecn_hold_clock =>
        intro i r0 hs'
        rcases hslot_rel i r0 hs' with ⟨hi_eq, hr_eq⟩ | ⟨_, hs⟩
        · subst i; subst r0; exact EcnHoldClock.of_closed hstate
        · exact (hclk.row_ecn_hold_clock i r0 hs).clock_mono (by rw [hs'_clk]; omega)
      case row_fresh_isn =>
        intro i r0 hs'
        rcases hslot_rel i r0 hs' with ⟨hi_eq, hr_eq⟩ | ⟨_, hs⟩
        · subst i; subst r0; exact FreshIsnClock.of_closed hstate
        · exact (hclk.row_fresh_isn i r0 hs).clock_mono (by rw [hs'_clk]; omega)
  -- 4. `HostQueueInv`:
  have hlive_cl : row.reports.close = .None := hRows.live_no_close_report at_ row hslot hne_cl
  have hlive_rst : row.reset = .None := hRows.live_no_reset at_ row hslot hne_cl
  have howed_l' : owedState (l ++ [ev1, ev2]) = owedState l := by
    unfold owedState; rw [owedFrom_append]
    obtain ⟨ost, host, -⟩ := hq_inv.owed_match
    rw [show owedFrom OwedState.empty l = some ost from host]
    simp [owedFrom, HostCalls.owedStep, ev1, ev2, noDeferredReply]
  have hq' : HostQueueInv mem laws s' (l ++ [ev1, ev2]) := by
    obtain ⟨ost, host, hlen_ost, hrep_ost, hnodup_ab, hab_fwd, hab_bwd⟩ := hq_inv.owed_match
    obtain ⟨prs, hprs, hnodup_prs, hpend_iff, hprs_iff⟩ := hq_inv.pending_reports_match
    have hprs_l' : pendingReports (l ++ [ev1, ev2]) = some (prs ++ [(nm, rep)]) := by
      unfold pendingReports; rw [pendingReportsFrom_append]
      rw [show pendingReportsFrom [] l = some prs from hprs]
      simp only [Option.bind_some, pendingReportsFrom, reportsStep, ev1, ev2, upsertReport_close _ _ _ hrep_or]
    have hnot_in_prs : (nm, rep) ∉ prs := by
      intro hmem
      obtain ⟨i, r0, hsi, hrid, hrp⟩ := (hprs_iff nm rep).mp hmem
      by_cases hi : i = at_
      · subst i
        obtain ⟨_, _, _, hr1⟩ := hsi; obtain ⟨_, _, _, hr0⟩ := hslot
        rw [hr0] at hr1; have hr_eq := Option.some.inj (ok_inj hr1); subst r0
        exact rowPendingReports_close_not_mem hlive_cl hrep_or hrp
      · exact hother_id_ne i r0 hi hrid
    have hnodup_prs' : (prs ++ [(nm, rep)]).Nodup := by
      rw [List.nodup_append]
      exact ⟨hnodup_prs, List.nodup_singleton _, fun a ha b hb heq => by
        simp only [List.mem_singleton] at hb; subst hb; subst heq; exact hnot_in_prs ha⟩
    refine ⟨⟨ost, by rw [howed_l']; exact host, by rw [hs'_len]; exact hlen_ost,
        fun k hk => by rw [hs'_owed, hs'_start]; exact hrep_ost k (by rw [← hs'_len]; exact hk),
        hnodup_ab, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro nm0 entry hmem
      obtain ⟨i, r0, ends0, seq0, tos0, hop0, tsp0, tsv0, tse0, hsi, hrid, hrst0, hom⟩ := hab_fwd nm0 entry hmem
      rcases hslot_fwd i r0 hsi with ⟨hi_eq, hr_eq⟩ | ⟨_, hsi'⟩
      · subst i; subst r0; rw [hlive_rst] at hrst0; cases hrst0
      · exact ⟨i, r0, ends0, seq0, tos0, hop0, tsp0, tsv0, tse0, hsi', hrid, hrst0, hom⟩
    · intro i r0 ends0 seq0 tos0 hop0 tsp0 tsv0 tse0 hsi hrst0
      rcases hslot_rel i r0 hsi with ⟨hi_eq, hr_eq⟩ | ⟨_, hsi0⟩
      · subst i; subst r0; rw [hreset, hlive_rst] at hrst0; cases hrst0
      · exact hab_bwd i r0 ends0 seq0 tos0 hop0 tsp0 tsv0 tse0 hsi0 hrst0
    · rintro ⟨i, r0, hsi, hne0, hdef_ne⟩
      rw [hs'_dm]
      rcases hslot_rel i r0 hsi with ⟨hi_eq, hr_eq⟩ | ⟨_, hsi0⟩
      · subst i; subst r0; exact absurd hstate hne0
      · exact hq_inv.deferred_rows_sync ⟨i, r0, hsi0, hne0, hdef_ne⟩
    · intro i r0 hsi hne0 hdef_ne
      rw [hs'_da]
      rcases hslot_rel i r0 hsi with ⟨hi_eq, hr_eq⟩ | ⟨_, hsi0⟩
      · subst i; subst r0; exact absurd hstate hne0
      · exact List.mem_append_left _ (hq_inv.deferred_row_logged i r0 hsi0 hne0 hdef_ne)
    · intro i r0 hsi hne0 hdef_ne
      rw [hs'_da]
      rcases hslot_rel i r0 hsi with ⟨hi_eq, hr_eq⟩ | ⟨_, hsi0⟩
      · subst i; subst r0; exact absurd hstate hne0
      · exact hq_inv.deferred_tw_live i r0 hsi0 hne0 hdef_ne
    · intro hdo; rw [hs'_len]; exact hq_inv.deferred_owed_imp (by rw [← hs'_dm]; exact hdo)
    · rw [hs'_dm]; exact hq_inv.deferred_mask_bits
    · intro hdm0; rw [hs'_da]; exact hq_inv.deferred_at_far (by rw [← hs'_dm]; exact hdm0)
    · intro hro; rw [hs'_rep] at hro; cases hro
    · intro hadv i r0 hsi
      have hadv0 : s.advice_owed = false := by rw [← hs'_adv]; exact hadv
      rcases hslot_rel i r0 hsi with ⟨hi_eq, hr_eq⟩ | ⟨_, hsi0⟩
      · subst i; subst r0; exact hadv_row hadv0
      · exact hq_inv.advice_owed_sound hadv0 i r0 hsi0
    · refine ⟨prs ++ [(nm, rep)], hprs_l', hnodup_prs', fun i r0 hsi => ?_, fun nm0 rp => ?_⟩
      · rcases hslot_rel i r0 hsi with ⟨hi_eq, hr_eq⟩ | ⟨_, hsi0⟩
        · subst i; subst r0
          have member : rep ∈ rowPendingReports row' :=
            (rowPendingReports_set_close hlive_cl hreports hcrep).mpr (.inl rfl)
          have pending : rowPendingReports row' ≠ [] := fun e => by rw [e] at member; exact List.not_mem_nil member
          rw [hreports]
          exact ⟨fun _ => pending, fun _ => rfl⟩
        · exact hpend_iff i r0 hsi0
      · simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq]
        rw [hprs_iff nm0 rp]
        constructor
        · rintro (⟨i, r0, hsi, hrid, hrp⟩ | ⟨rfl, rfl⟩)
          · rcases hslot_fwd i r0 hsi with ⟨hi_eq, hr_eq⟩ | ⟨_, hsi'⟩
            · subst i; subst r0
              exact ⟨at_, row', hslot_at', by rw [hrec_id']; exact hrid,
                (rowPendingReports_set_close hlive_cl hreports hcrep).mpr (.inr hrp)⟩
            · exact ⟨i, r0, hsi', hrid, hrp⟩
          · exact ⟨at_, row', hslot_at', hrec_id',
              (rowPendingReports_set_close hlive_cl hreports hcrep).mpr (.inl rfl)⟩
        · rintro ⟨i, r0, hsi, hrid, hrp⟩
          rcases hslot_rel i r0 hsi with ⟨hi_eq, hr_eq⟩ | ⟨_, hsi0⟩
          · subst i; subst r0
            rcases (rowPendingReports_set_close hlive_cl hreports hcrep).mp hrp with rfl | hrp0
            · right; exact ⟨by rw [hrec_id'] at hrid; exact hrid.symm, rfl⟩
            · left; exact ⟨at_, row, hslot, by rw [hrec_id'] at hrid; exact hrid, hrp0⟩
          · left; exact ⟨i, r0, hsi0, hrid, hrp⟩
  -- 5. Name preservation & untouched-row `RowMatchesInc`:
  have hnames_eq : ∀ n, n ∈ names (toHostLog (l ++ [ev1, ev2])) ↔ n ∈ names (toHostLog l) := by
    intro n
    rw [toHostLog_append, names_append, List.mem_append]
    simp only [ev1, ev2, toHostLog, names, List.mem_cons, List.not_mem_nil, or_false]
    exact ⟨fun h0 => h0.elim id (fun h1 => h1.elim (fun heq => heq ▸ hmatch0.in_names)
      (fun heq => heq ▸ hmatch0.in_names)), Or.inl⟩
  have hmatch_other : ∀ i r0 inc0, i ≠ at_ →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId i r0) r0 inc0 →
      RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ [ev1, ev2]) (slotRecordId i r0) r0 inc0 := by
    intro i r0 inc0 hne_i hm0
    have hto : toHostLog (l ++ [ev1, ev2]) =
        (toHostLog l ++ [.conn nm ⟨some inc.pair, none, .entry (.received x m)⟩]) ++
        [.conn nm ⟨none, none, .entry (.report t rep)⟩] := by
      rw [toHostLog_append]; simp [ev1, ev2, toHostLog, List.append_assoc]
    have hsub_eq : subLog (slotRecordId i r0) (toHostLog (l ++ [ev1, ev2])) =
        subLog (slotRecordId i r0) (toHostLog l) := by
      rw [hto, subLog_append, subLog_append]
      have hne_id : nm ≠ slotRecordId i r0 := (hother_id_ne i r0 hne_i).symm
      simp [subLog, hne_id]
    exact { hm0 with
      in_names := (hnames_eq _).mpr hm0.in_names
      listen_sync := fun hlis => by
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hm0.listen_sync hlis
        refine ⟨h1, h2, h3, ?_, h5, by rw [hsub_eq]; exact h6⟩
        rw [hto,
          awaitsAt_snoc_nonOpen (slotRecordId i r0) nm _ _ rfl,
          awaitsAt_snoc_nonOpen (slotRecordId i r0) nm (toHostLog l) _ rfl]
        exact h4
      syn_recv_listen_carried := fun hsr hop htw => by
        have carried := hm0.syn_recv_listen_carried hsr hop htw
        rw [hto,
          awaitsAt_snoc_nonOpen (slotRecordId i r0) nm _ _ rfl,
          awaitsAt_snoc_nonOpen (slotRecordId i r0) nm (toHostLog l) _ rfl]
        exact carried }
  -- 6. `RowsInv`:
  have hreop_clean' : ∀ nm0 ∈ names (toHostLog (l ++ [ev1, ev2])), ∀ inc0 ∈ cs2 nm0,
      ∀ y m0, (inc0.start = .reopened ∧
        inc0.carried.getLast? = some (.entry (.received y m0))) →
        y.d.queued = [] ∧ y.seg.header.flags.fin = false := by
    intro nm0 hnm0 inc0 hinc0 y m0 hcar
    have hnm_l := (hnames_eq nm0).mp hnm0
    rw [hcs2_eq] at hinc0
    by_cases heq : nm0 = nm
    · subst heq
      simp only [↓reduceIte, List.mem_append, List.mem_singleton] at hinc0
      rcases hinc0 with hp | rfl
      · exact hRows.reopen_no_syn_data _ hnm_l inc0 (by rw [hcs_nm]; exact List.mem_append_left _ hp) y m0 hcar
      · exact hRows.reopen_no_syn_data _ hnm_l inc hinc_mem y m0 hcar
    · simp only [heq, ↓reduceIte] at hinc0
      exact hRows.reopen_no_syn_data _ hnm_l inc0 hinc0 y m0 hcar
  have noListen : nextStart inc2.toConn ≠ .listen := by
    unfold nextStart
    rw [show inc2.toConn.proto = inc.proto ++ [.received x] from hproto2,
      List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    simp [hrst]
  have listenClean : ∀ nm0 ∈ names (toHostLog (l ++ [ev1, ev2])), ∀ inc0 ∈ cs2 nm0,
      nextStart inc0.toConn = .listen → proj (entries (startPrefix inc0.agreed inc0.log)) = [] := by
    intro nm0 named inc0 member listens
    have oldNamed := (hnames_eq nm0).mp named
    rw [hcs2_eq] at member
    by_cases same : nm0 = nm
    · subst nm0
      simp only [↓reduceIte, List.mem_append, List.mem_singleton] at member
      rcases member with previous | rfl
      · exact hRows.listen_start_clean nm oldNamed inc0
          (by rw [hcs_nm]; exact List.mem_append_left _ previous) listens
      · exact False.elim (noListen listens)
    · simp only [same, ↓reduceIte] at member
      exact hRows.listen_start_clean nm0 oldNamed inc0 member listens
  have hRows' : RowsInv mem laws config key s' cs2 (l ++ [ev1, ev2]) := by
    refine hRows.keep (gen := hs'_gen) (fun i g hnm => by
      have hnm_l := (hnames_eq _).mp hnm
      exact hnm_l)
      ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hreop_clean', listenClean,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · obtain ⟨n, hc, hle⟩ := hRows.count_ok; exact ⟨n, by rw [hs'_cnt]; exact hc, hle⟩
    · intro i r0 hs'
      rcases hslot_rel i r0 hs' with ⟨hi_eq, hr_eq⟩ | ⟨_, hs⟩
      · subst i; subst r0; exact hcold'
      · exact hRows.cold_mask_sound i r0 hs
    · intro i r0 hs' hne0
      rcases hslot_rel i r0 hs' with ⟨hi_eq, hr_eq⟩ | ⟨_, hs⟩
      · subst i; subst r0; exact absurd hstate hne0
      · exact hRows.live_no_reset i r0 hs hne0
    · intro i r0 hs' hne0
      rcases hslot_rel i r0 hs' with ⟨hi_eq, hr_eq⟩ | ⟨_, hs⟩
      · subst i; subst r0; exact absurd hstate hne0
      · exact hRows.live_no_close_report i r0 hs hne0
    · intro i r0 hs' established
      rcases hslot_rel i r0 hs' with ⟨hi_eq, hr_eq⟩ | ⟨_, hs⟩
      · subst i; subst r0; rw [hstate] at established; cases established
      · exact hRows.est_fin_none i r0 hs established
    · intro i r0 hs' established
      rcases hslot_rel i r0 hs' with ⟨hi_eq, hr_eq⟩ | ⟨_, hs⟩
      · subst i; subst r0; rw [hstate] at established; cases established
      · exact hRows.est_recv_fin i r0 hs established
    · intro i r0 hs'
      rcases hslot_rel i r0 hs' with ⟨hi_eq, hr_eq⟩ | ⟨_, hs⟩
      · subst i; subst r0; rw [hrx_st]; exact hRows.rx_shift_eq at_ row hslot
      · exact hRows.rx_shift_eq i r0 hs
    · intro i r0 hs'
      rcases hslot_rel i r0 hs' with ⟨hi_eq, hr_eq⟩ | ⟨_, hs⟩
      · subst i; subst r0
        rw [hretrans_lim]
        exact hRows.retrans_limits_wf at_ row hslot
      · exact hRows.retrans_limits_wf i r0 hs
    · intro i r0 hs' hft0
      rcases hslot_rel i r0 hs' with ⟨hi_eq, hr_eq⟩ | ⟨_, hs⟩
      · subst i; subst r0; rw [hstate] at hft0; exact False.elim hft0
      · exact hRows.syn_una_iss_sync i r0 hs hft0
    · intro i r0 hs' hft0
      rcases hslot_rel i r0 hs' with ⟨hi_eq, hr_eq⟩ | ⟨_, hs⟩
      · subst i; subst r0; rw [hstate] at hft0; exact False.elim hft0
      · exact hRows.ts_offset_sync i r0 hs hft0
    · intro i r0 hs' hft0
      rcases hslot_rel i r0 hs' with ⟨hi_eq, hr_eq⟩ | ⟨_, hs⟩
      · subst i; subst r0; rw [hstate] at hft0; exact False.elim hft0
      · exact hRows.receive_shift_sync i r0 hs hft0
    · intro i r0 hs'
      rcases hslot_rel i r0 hs' with ⟨hi_eq, hr_eq⟩ | ⟨_, hs⟩
      · subst i; subst r0
        have hfw := (hRows.slot_wf at_ row hslot).connected hft
        exact ⟨(fun _ => by rw [hrx_edge, hrx_next]; exact hfw.window_limit),
          (fun h => by rw [hstate] at h; cases h),
          (fun h => by rw [hstate] at h; cases h)⟩
      · exact hRows.pre_sync_clean i r0 hs
    · intro i r0 hs' hft0
      rcases hslot_rel i r0 hs' with ⟨hi_eq, hr_eq⟩ | ⟨_, hs⟩
      · subst i; subst r0; rw [hstate] at hft0; exact False.elim hft0
      · exact hRows.send_max_le_buf i r0 hs hft0
    · intro nm0 hnm0 inc0 hinc0 hcr
      have hnm_l := (hnames_eq nm0).mp hnm0
      rw [hcs2_eq] at hinc0
      by_cases heq : nm0 = nm
      · subst heq
        simp only [↓reduceIte, List.mem_append, List.mem_singleton] at hinc0
        rcases hinc0 with hp | rfl
        · exact hRows.all_syns_ws _ hnm_l inc0 (by rw [hcs_nm]; exact List.mem_append_left _ hp) hcr
        · rw [hproto2] at hcr ⊢
          have hcr0 : crossingSyns inc.proto = false := by
            rw [crossingSyns_snoc_nonProcess _ _ hne] at hcr; exact hcr
          rw [ourSyns_snoc_received, peerSyns_snoc_nonProcess _ _ hne hnc]
          exact hRows.all_syns_ws _ hnm_l inc hinc_mem hcr0
      · simp only [heq, ↓reduceIte] at hinc0
        exact hRows.all_syns_ws _ hnm_l inc0 hinc0 hcr
    · -- slot_wf
      intro i r0 hs'
      rcases hslot_rel i r0 hs' with ⟨hi_eq, hr_eq⟩ | ⟨hne_i, hs⟩
      · subst i; subst r0
        have hwf0 := hRows.slot_wf at_ row hslot
        have hruns_empty : ∀ {lo hi : Nat} (r : assemble.Runs Rn), r.len = 0#usize →
            TcpLayerSackInv.RunsInv (runsLaw laws) r lo hi := by
          intro lo hi r hlen0
          have hr_eq : r = { r with len := 0#usize } := by cases r; simp at hlen0; subst hlen0; rfl
          rw [hr_eq]
          exact TcpLayerTopDataArriveText.runsInv_clear (runsLaw laws) r lo hi
        refine ⟨hrx_wf, htx_wf,
          by rw [hrx_st]; exact hwf0.recv_storage,
          by rw [htx_st]; exact hwf0.send_storage,
          by rw [hearly_rows]; exact hwf0.early_rows,
          by rw [hsacked_rows]; exact hwf0.sacked_rows,
          hruns_empty row'.sacked hsacked_len,
          hruns_empty row'.early hearly_len,
          by rw [hack_delay]; exact hwf0.ack_delay_le,
          hchal,
          by rw [hka_ms]; exact hwf0.keep_alive_ms_ok,
          by rw [hut_ms]; exact hwf0.user_timeout_ms_ok,
          by rw [hidle, hka_ms, hut_ms]; exact hwf0.idle_off_iff,
          (fun _ => ⟨by rw [howes, hreset, hlive_rst], by rw [htimers]; unfold conn.Timers.NONE; rfl, hdef0⟩),
          (fun hlis => by rw [hstate] at hlis; cases hlis),
          (fun hft' => by rw [hstate] at hft'; exact False.elim hft')⟩
      · have hwf := hRows.slot_wf i r0 hs
        have hcs_eq : cs2 (slotRecordId i r0) = cs (slotRecordId i r0) := by
          rw [hcs2_eq]; simp [hother_id_ne i r0 hne_i]
        refine { hwf with
            listener := ?_
            connected := ?_ }
        · intro hst
          obtain ⟨hwk, inc0, hgl, hm0, hg⟩ := hwf.listener hst
          exact ⟨hwk, inc0, by rw [hcs_eq]; exact hgl, hmatch_other i r0 inc0 hne_i hm0, hg⟩
        · intro hft0
          have hft_wf := hwf.connected hft0
          obtain ⟨inc0, hgl, hm0, hg⟩ := (hRows.connected hs hft0).matched
          exact { hft_wf with
              matched := ⟨inc0, by rw [hcs_eq]; exact hgl, hmatch_other i r0 inc0 hne_i hm0, hg⟩ }
    · -- closed_inc_ended
      intro nm0 hnm0 inc0 hinc0 hno
      have hnm_l := (hnames_eq nm0).mp hnm0
      by_cases hcase : nm0 = nm ∧ inc0 = inc2
      · obtain ⟨rfl, rfl⟩ := hcase
        refine ⟨hend2, ?_, closed_inc_ended_timed_of_rowsInv hclk' hR2 hreop_clean' listenClean hnm0 hinc0 hend2⟩
        refine ⟨net, hnet, ?_, ?_, ?_, fun _ => hend2, ?_, fun _ => Or.inr hend2, fun _ => hend2,
          fun _ _ _ _ _ => Or.inr (Or.inr hend2), fun _ _ _ _ _ _ _ => Or.inr hend2⟩
        · show EndpointTraceUntimed _ _ _ _ _ inc.agreed (entries inc2.log) inc.start.isReopened
          have : entries inc2.log = (entries inc.log ++ [.received x m]) ++ [.report t rep] := by
            rw [hent2]; simp
          rw [this]; exact htr2
        · rw [hproto2]; exact owedReplies_snoc_reset inc.agreed inc.proto x hrst
        · rw [hproto2]; exact pendingAbort_snoc_rx inc.agreed inc.proto x
        · rw [hent2]
          exact noPendingEndpointObligations_snoc_reset_report tcpEndpointConfig inc.agreed _ _ x m t rep hrst hflt_at
            hmatch0.no_pending_obl
      · have hinc_l : inc0 ∈ cs nm0 := by
          rw [hcs2_eq] at hinc0
          by_cases heq : nm0 = nm
          · subst heq
            simp only [↓reduceIte, List.mem_append, List.mem_singleton] at hinc0
            rcases hinc0 with hp | rfl
            · rw [hcs_nm]; exact List.mem_append_left _ hp
            · exact absurd ⟨rfl, rfl⟩ hcase
          · simpa [heq] using hinc0
        have hno_l : ¬ ActiveRowOwns mem laws s l nm0 inc0 := by
          rintro ⟨i, r0, hs, hne0, hnm_i, hm0⟩
          by_cases hi : i = at_
          · subst i
            obtain ⟨_, _, _, hr1⟩ := hs; obtain ⟨_, _, _, hr0⟩ := hslot
            rw [hr0] at hr1; have hr_eq := Option.some.inj (ok_inj hr1); subst r0
            have hnm_eq : nm0 = nm := hnm_i.symm; subst nm0
            rw [hcs2_eq] at hinc0
            simp only [show slotRecordId at_ row = nm from rfl, ↓reduceIte,
              List.mem_append, List.mem_singleton] at hinc0
            rcases hinc0 with hp | rfl
            · have hlk := hrec_nm.2.1; rw [hcs_nm] at hlk
              have hend_t := TcpLayerTopDataRelOnTime.linked_init_ended hlk inc0 hp
              rw [hm0.not_ended] at hend_t; cases hend_t
            · exact absurd ⟨rfl, rfl⟩ hcase
          · exact hno ⟨i, r0, (hslot_fwd i r0 hs).resolve_left (fun h0 => hi h0.1) |>.2,
              hne0, hnm_i, by rw [← hnm_i]; exact hmatch_other i r0 inc0 hi (hnm_i ▸ hm0)⟩
        obtain ⟨hend, hunt, _⟩ := hRows.closed_inc_ended nm0 hnm_l inc0 hinc_l hno_l
        exact ⟨hend, hunt, closed_inc_ended_timed_of_rowsInv hclk' hR2 hreop_clean' listenClean hnm0 hinc0 hend⟩
    · -- unique_tcb
      intro i j r1 r2 hne_ij hs1 hs2 hf1 hf2
      rcases hslot_rel i r1 hs1 with ⟨hi_eq, hr1_eq⟩ | ⟨_, h1⟩
      · subst i; subst r1; rw [hstate] at hf1; exact False.elim hf1
      · rcases hslot_rel j r2 hs2 with ⟨hj_eq, hr2_eq⟩ | ⟨_, h2⟩
        · subst j; subst r2; rw [hstate] at hf2; exact False.elim hf2
        · exact hRows.unique_tcb i j r1 r2 hne_ij h1 h2 hf1 hf2
    · -- unique_listen
      intro i j r1 r2 hne_ij hs1 hs2 hl1 hl2
      rcases hslot_rel i r1 hs1 with ⟨hi_eq, hr1_eq⟩ | ⟨_, h1⟩
      · subst i; subst r1; rw [hstate] at hl1; cases hl1
      · rcases hslot_rel j r2 hs2 with ⟨hj_eq, hr2_eq⟩ | ⟨_, h2⟩
        · subst j; subst r2; rw [hstate] at hl2; cases hl2
        · exact hRows.unique_listen i j r1 r2 hne_ij h1 h2 hl1 hl2
    · -- reopen_saved_sync
      intro i r0 inc0 hact_i hftw
      rcases hslot_rel i r0 hact_i.1 with ⟨hi_eq, hr_eq⟩ | ⟨hne_i, hs⟩
      · subst i; subst r0; exact absurd hstate hact_i.2.1
      · have hcs_eq : cs2 (slotRecordId i r0) = cs (slotRecordId i r0) := by
          rw [hcs2_eq]; simp [hother_id_ne i r0 hne_i]
        have hgl : (cs (slotRecordId i r0)).getLast? = some inc0 := by rw [← hcs_eq]; exact hact_i.2.2.1
        have hwf_i := hRows.slot_wf i r0 hs
        have hm0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId i r0) r0 inc0 := by
          cases hst : r0.state with
          | Closed => exact absurd hst hact_i.2.1
          | Listen =>
            obtain ⟨_, inc1', hgl1, hm1, _⟩ := hwf_i.listener hst
            rw [hgl1] at hgl; obtain rfl := Option.some.inj hgl; exact hm1
          | SynSent | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck | TimeWait =>
            have hft_i : HasFourTuple r0.state := by rw [hst]; trivial
            obtain ⟨inc1', hgl1, hm1, _⟩ := (hRows.connected hs hft_i).matched
            rw [hgl1] at hgl; obtain rfl := Option.some.inj hgl; exact hm1
        have hact0 : ActiveRowInc mem laws s cs l i r0 inc0 := ⟨hs, hact_i.2.1, hgl, hm0⟩
        obtain ⟨h1, h2, saved, pre, prev, savedRead, records, body, bodySeat⟩ :=
          hRows.reopen_saved_sync i r0 inc0 hact0 hftw
        exact ⟨h1, h2, saved, pre, prev, savedRead, by rw [hcs_eq]; exact records, body, bodySeat⟩
  -- Helper: active row in `(s', cs2, l ++ [ev1, ev2])` is strictly an untouched slot `i ≠ at_`:
  have hact_to_old : ∀ i r0 inc0, ActiveRowInc mem laws s' cs2 (l ++ [ev1, ev2]) i r0 inc0 →
      i ≠ at_ ∧ ActiveRowInc mem laws s cs l i r0 inc0 := by
    intro i r0 inc0 hact_i
    rcases hslot_rel i r0 hact_i.1 with ⟨hi_eq, hr_eq⟩ | ⟨hne_i, hs⟩
    · subst i; subst r0; exact absurd hstate hact_i.2.1
    · have hcs_eq : cs2 (slotRecordId i r0) = cs (slotRecordId i r0) := by
        rw [hcs2_eq]; simp [hother_id_ne i r0 hne_i]
      have hgl : (cs (slotRecordId i r0)).getLast? = some inc0 := by rw [← hcs_eq]; exact hact_i.2.2.1
      have hwf_i := hRows.slot_wf i r0 hs
      have hm0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId i r0) r0 inc0 := by
        cases hst : r0.state with
        | Closed => exact absurd hst hact_i.2.1
        | Listen =>
          obtain ⟨_, inc1', hgl1, hm1, _⟩ := hwf_i.listener hst
          rw [hgl1] at hgl; obtain rfl := Option.some.inj hgl; exact hm1
        | SynSent | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck | TimeWait =>
          have hft_i : HasFourTuple r0.state := by rw [hst]; trivial
          obtain ⟨inc1', hgl1, hm1, _⟩ := (hRows.connected hs hft_i).matched
          rw [hgl1] at hgl; obtain rfl := Option.some.inj hgl; exact hm1
      exact ⟨hne_i, hs, hact_i.2.1, hgl, hm0⟩
  -- 7. `NotBeforeInv`:
  have hNB' : NotBeforeInv mem laws s' cs2 (l ++ [ev1, ev2]) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i r0 inc0 hact_i hrt_ne
      exact hNB.rto_floor i r0 inc0 (hact_to_old i r0 inc0 hact_i).2 hrt_ne
    · intro i r0 inc0 hact_i hper_ne
      exact hNB.persist_floor i r0 inc0 (hact_to_old i r0 inc0 hact_i).2 hper_ne
    · intro i r0 inc0 hact_i
      exact (hNB.persist_at_una i r0 inc0 (hact_to_old i r0 inc0 hact_i).2).clock_mono (by
        rw [hs'_clk]; omega)
    · intro i r0 inc0 hact_i htw
      exact hNB.time_wait_exact i r0 inc0 (hact_to_old i r0 inc0 hact_i).2 htw
    · intro i r0 hs' hne_tw
      rcases hslot_rel i r0 hs' with ⟨hi_eq, hr_eq⟩ | ⟨_, hs⟩
      · subst i; subst r0; exact ⟨by rw [htimers]; unfold conn.Timers.NONE; rfl, hreopen_tw⟩
      · exact hNB.time_wait_only i r0 hs hne_tw
    · intro i r0 hs' hut_ne
      rcases hslot_rel i r0 hs' with ⟨hi_eq, hr_eq⟩ | ⟨_, hs⟩
      · subst i; subst r0; exact absurd hut_at hut_ne
      · exact hNB.user_timeout_valid i r0 hs hut_ne
    · intro i r0 hs' hid_ne
      rcases hslot_rel i r0 hs' with ⟨hi_eq, hr_eq⟩ | ⟨_, hs⟩
      · subst i; subst r0; rw [htimers] at hid_ne; unfold conn.Timers.NONE at hid_ne; exact absurd rfl hid_ne
      · exact hNB.idle_positive_and_eligible i r0 hs hid_ne
    · intro i r0 hs'
      rcases hslot_rel i r0 hs' with ⟨hi_eq, hr_eq⟩ | ⟨_, hs⟩
      · subst i; subst r0
        refine ⟨by rw [htimers, hka_at, hut_at]; unfold conn.Timers.NONE; simp,
          fun _ => hka_owed,
          fun _ => ⟨hka_at, hut_at, hka_owed⟩,
          fun _ => ⟨by unfold keepAliveDeadline; rw [hka_at, hstate]; simp,
                    by unfold userTimeoutDeadline; rw [hut_at, hstate]; simp⟩,
          KaOwedDue.of_no hka_owed⟩
      · exact hNB.idle_deadlines_exact i r0 hs
    · intro i r0 hs'
      rcases hslot_rel i r0 hs' with ⟨hi_eq, hr_eq⟩ | ⟨_, hs⟩
      · subst i; subst r0; rw [hrtt_cfg]; exact hNB.rtt_min_floor at_ row hslot
      · exact hNB.rtt_min_floor i r0 hs
    · intro i r0 hs'
      rcases hslot_rel i r0 hs' with ⟨hi_eq, hr_eq⟩ | ⟨_, hs⟩
      · subst i; subst r0; rw [htimers]; unfold conn.Timers.NONE; simp
      · exact hNB.timers_wake_eq i r0 hs
  -- 8. `DueInv`:
  have hDue' : DueInv mem laws s' cs2 (l ++ [ev1, ev2]) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i r0 inc0 hact_i how_ne
      exact hDue.owed_conn_replies i r0 inc0 (hact_to_old i r0 inc0 hact_i).2 how_ne
    · intro i r0 inc0 hact_i hss_i hnx
      exact (hDue.active_open_syn_due i r0 inc0 (hact_to_old i r0 inc0 hact_i).2 hss_i hnx).imp id (fun h2 => ⟨h2.1, h2.2.imp id (fun h3 => by rw [hs'_clk]; omega)⟩)
    · intro i r0 inc0 idx rx hact_i hidx hneeds hno_ack
      obtain ⟨h1, h2, h3, hdisj⟩ := hDue.ack_deadline_armed i r0 inc0 idx rx
        (hact_to_old i r0 inc0 hact_i).2 hidx hneeds hno_ack
      refine ⟨h1, h2, h3, ?_⟩
      rcases hdisj with h1' | ⟨ha, hdef, hsub⟩ | h3'
      · exact Or.inl h1'
      · refine Or.inr (Or.inl ⟨ha, hdef, ?_⟩)
        rcases hsub with hdb | hle_c
        · exact Or.inl (ackDeferredBelow_mono (fun _ h0 => List.mem_append_left _ h0) hdb)
        · exact Or.inr (Nat.le_trans hle_c (by rw [hs'_clk]; omega))
      · exact Or.inr (Or.inr h3')
    · intro i r0 inc0 t0 hact_i heo
      obtain ⟨hlt, hdisj⟩ := hDue.unacked_rto_armed i r0 inc0 t0 (hact_to_old i r0 inc0 hact_i).2 heo
      refine ⟨hlt, ?_⟩
      rcases hdisj with hrd | hrt | hsat
      · exact Or.inl hrd
      · exact Or.inr (Or.inl hrt)
      · exact Or.inr (Or.inr (hsat.clock_mono (by rw [hs'_clk]; omega)))
    · intro i r0 inc0 hact_i hlt
      exact (hDue.unacked_retransmit_armed i r0 inc0 (hact_to_old i r0 inc0 hact_i).2 hlt).imp_right
        (fun h => h.imp_left (fun hsat => hsat.clock_mono (by rw [hs'_clk]; omega)))
    · intro i r0 inc0 b0 hact_i hpw hbuf
      obtain ⟨hz1, hz2⟩ := hDue.zwp_armed i r0 inc0 b0 (hact_to_old i r0 inc0 hact_i).2 hpw hbuf
      refine ⟨fun heq => ?_, fun hlt => ?_⟩
      · rcases hz1 heq with hrd | hp | hrt_zwp | hsat
        · exact Or.inl hrd
        · exact Or.inr (Or.inl hp)
        · exact Or.inr (Or.inr (Or.inl hrt_zwp))
        · exact Or.inr (Or.inr (Or.inr (hsat.clock_mono (by rw [hs'_clk]; omega))))
      · rcases hz2 hlt with hrd | hrt | hsat
        · exact Or.inl hrd
        · exact Or.inr (Or.inl hrt)
        · exact Or.inr (Or.inr (hsat.clock_mono (by rw [hs'_clk]; omega)))
    · intro i r0 inc0 hact_i hfin
      rcases hDue.fin_queued_progress i r0 inc0 (hact_to_old i r0 inc0 hact_i).2 hfin with a | b | c | d
      · exact Or.inl a
      · exact Or.inr (Or.inl b)
      · exact Or.inr (Or.inr (Or.inl c))
      · exact Or.inr (Or.inr (Or.inr (by rw [hs'_clk]; omega)))
    · intro i r0 inc0 hact_i hfin huna hlen
      exact hDue.fin_queued_ready i r0 inc0 (hact_to_old i r0 inc0 hact_i).2 hfin huna hlen
    · intro i r0 inc0 hact_i hft_i hne_ss hpos heq
      rcases hDue.unsent_progress i r0 inc0 (hact_to_old i r0 inc0 hact_i).2 hft_i hne_ss hpos heq with a | b | c
      · exact Or.inl a
      · exact Or.inr (Or.inl b)
      · exact Or.inr (Or.inr (by rw [hs'_clk]; omega))
    · intro i r0 hs' hrst_ne
      rcases hslot_rel i r0 hs' with ⟨hi_eq, hr_eq⟩ | ⟨_, hs⟩
      · subst i; subst r0; exact absurd (hreset.trans hlive_rst) hrst_ne
      · exact hDue.pending_reset_tracked i r0 hs hrst_ne
    · intro i r0 inc0 hact_i hnot_np
      obtain ⟨h1, _⟩ := hDue.pending_report_pullable i r0 inc0 (hact_to_old i r0 inc0 hact_i).2 hnot_np
      exact ⟨h1, hs'_rep⟩
  -- 9. `Allowed` & `Kept`:
  have unmatched : UnmatchedIcmpOk (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (l ++ [ev1, ev2]) := by
    apply unmatchedIcmpOk_append hrel.kept.allowed.2.2.2.2.1
    intro e member ti prot equal
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · change CallsEv.host _ = CallsEv.unmatchedIcmp ti prot at equal
      cases equal
    · change CallsEv.queueReport _ _ _ = CallsEv.unmatchedIcmp ti prot at equal
      cases equal
  have hall_exact : r.Allowed (l ++ [ev1, ev2]) := by
    obtain ⟨ost, host, -⟩ := hq'.owed_match
    obtain ⟨prs, hprs, -⟩ := hq'.pending_reports_match
    exact ⟨⟨cs2, hR2⟩, ⟨ost, host⟩, ⟨prs, hprs⟩, hnd2, unmatched,
      TcpLayerTopRecoverable.hostChallengeThrottleOk_without_host_limit rfl⟩
  have hkept' : Kept r tcpReading (l ++ [ev1, ev2]) (h ++ [.below b]) :=
    kept_snoc_arrive_burst hrel.kept b nm inc.pair x m hb rfl rfl rfl rfl hall_exact
  -- 10. `At` & `OnTime`:
  have hat' : r.At t [ev1, ev2] := by
    intro e0 he0 te hte
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he0
    rcases he0 with rfl | rfl
    · simp only [r, tcpHostForm, HostCalls.form, CallsEv.time, HostEv.time, Ev.time, Entry.time, ev1,
        Option.some.injEq] at hte
      exact hte.symm.trans hxt
    · simp only [r, tcpHostForm, HostCalls.form, CallsEv.time, ev2, Option.some.injEq] at hte
      exact hte.symm
  have hot' : OnTime r l [ev1, ev2] t t := by
    intro hrec
    have hsub : ∀ z ∈ l, z ∈ l ++ [ev1, ev2] := fun _ hz => List.mem_append_left _ hz
    refine recoverable_of_tcpTopInv_step hrec hclk hR hRows hclk' hq' hR2 hRows'
      hsub hle_l (by rw [hlat2]) ?_ ?_ unmatched
    · intro i r0 inc0 hact_i
      have hne_i := (hact_to_old i r0 inc0 hact_i).1
      left
      exact ⟨by rw [hcs2_eq]; simp [hother_id_ne i r0 hne_i], (hnames_eq _).mp hact_i.2.2.2.in_names⟩
    · intro nm0 hnm0 inc0 hinc0 hno
      have hnm_l := (hnames_eq nm0).mp hnm0
      by_cases hcase : nm0 = nm ∧ inc0 = inc2
      · obtain ⟨rfl, rfl⟩ := hcase
        right
        have hproto_le_l : ∀ ev0 ∈ inc.proto, ev0.time ≤ t := by
          intro ev0 hev0
          have h1' := inc_proto_time_le_of_host_le hR hclk.host_time_le hmatch0.in_names inc hinc_mem ev0 hev0
          rw [hclk.clock_eq] at h1'; exact Nat.le_trans h1' hle_l
        obtain ⟨hd0, hfr0⟩ := TcpLayerTopDataAlign.ackDeadlines_and_fresh_of_recoverable hrec hR hmatch0.in_names
          hcs_nm hmatch0.not_ended (hRows.reopen_no_syn_data nm hmatch0.in_names)
          (hRows.listen_start_clean nm hmatch0.in_names) hproto_le_l
        rw [hproto2]
        refine ⟨?_, ?_⟩
        · -- AckDeadlinesOkCalls
          intro idx j rx hij hidx hneeds ⟨ej, hej, hle_ej⟩
          have hlt_idx : idx < inc.proto.length := by
            have hle_i : idx ≤ inc.proto.length := by
              have := (List.getElem?_eq_some_iff.mp hidx).1; simp at this; omega
            rcases Nat.lt_or_eq_of_le hle_i with hlt | heq
            · exact hlt
            · subst heq; simp at hidx; subst hidx
              unfold needsAck at hneeds; rw [rx_taken_false_of_ne_process hne] at hneeds; cases hneeds
          rw [getElem?_snoc_lt hlt_idx] at hidx
          rw [take_snoc_of_le (Nat.le_of_lt hlt_idx)] at hneeds
          have hle_j : j ≤ inc.proto.length := by
            have := (List.getElem?_eq_some_iff.mp hej).1; simp at this; omega
          rcases Nat.lt_or_eq_of_le hle_j with hltj | heqj
          · rw [getElem?_snoc_lt hltj] at hej
            rcases hd0 idx j rx hij hidx hneeds ⟨ej, hej, hle_ej⟩ with ⟨k, tx, hik, hkj, hk, htk, hacks⟩ | hdb
            · left
              exact ⟨k, tx, hik, hkj, by rw [getElem?_snoc_lt (by omega)]; exact hk, htk,
                by rw [take_snoc_of_le (Nat.le_of_lt hlt_idx)]; exact hacks⟩
            · exact Or.inr (ackDeferredBelow_mono hsub hdb)
          · subst heqj; simp at hej; subst hej
            have hxt_le : rx.t + ackDelayMs ≤ t := by simpa [Event.time, hxt] using hle_ej
            rcases hfr0 idx rx hidx hneeds hxt_le with ⟨k, tx, hik, hkl, hk, htk, hacks⟩ | hdb
            · left
              exact ⟨k, tx, hik, hkl, by rw [getElem?_snoc_lt hkl]; exact hk, htk,
                by rw [take_snoc_of_le (Nat.le_of_lt hlt_idx)]; exact hacks⟩
            · exact Or.inr (ackDeferredBelow_mono hsub hdb)
        · -- FinishedAckOkCalls: either rx.t + 500 ≤ t (covered by hfr0) or t < rx.t + 500 (ended at inc.proto.length!)
          intro idx rx hidx hneeds
          have hlt_idx : idx < inc.proto.length := by
            have hle_i : idx ≤ inc.proto.length := by
              have := (List.getElem?_eq_some_iff.mp hidx).1; simp at this; omega
            rcases Nat.lt_or_eq_of_le hle_i with hlt | heq
            · exact hlt
            · subst heq; simp at hidx; subst hidx
              unfold needsAck at hneeds; rw [rx_taken_false_of_ne_process hne] at hneeds; cases hneeds
          rw [getElem?_snoc_lt hlt_idx] at hidx
          rw [take_snoc_of_le (Nat.le_of_lt hlt_idx)] at hneeds
          by_cases hle_t : rx.t + ackDelayMs ≤ t
          · rcases hfr0 idx rx hidx hneeds hle_t with ⟨k, tx, hik, hkl, hk, htk, hacks⟩ | hdb
            · left
              exact ⟨k, tx, hik, by rw [getElem?_snoc_lt hkl]; exact hk, Or.inl htk,
                by rw [take_snoc_of_le (Nat.le_of_lt hlt_idx)]; exact hacks⟩
            · right
              refine ⟨inc.proto.length, .received x, hlt_idx, by simp, Or.inr (ackDeferredBelow_mono hsub hdb), ?_⟩
              rw [List.take_of_length_le (by simp)]
              exact ended_snoc_reset inc.proto x hrst
          · right
            refine ⟨inc.proto.length, .received x, hlt_idx, by simp,
              Or.inl (by simp only [Event.time, hxt]; change t < rx.t + ackDelayMs; omega), ?_⟩
            rw [List.take_of_length_le (by simp)]
            exact ended_snoc_reset inc.proto x hrst
      · have hinc_l : inc0 ∈ cs nm0 := by
          rw [hcs2_eq] at hinc0
          by_cases heq : nm0 = nm
          · subst heq
            simp only [↓reduceIte, List.mem_append, List.mem_singleton] at hinc0
            rcases hinc0 with hp | rfl
            · rw [hcs_nm]; exact List.mem_append_left _ hp
            · exact absurd ⟨rfl, rfl⟩ hcase
          · simpa [heq] using hinc0
        have hno_l : ¬ ActiveRowOwns mem laws s l nm0 inc0 := by
          rintro ⟨i, r0, _, _, _, hm0⟩
          have hend_t := (hRows'.closed_inc_ended nm0 hnm0 inc0 hinc0 hno).1
          rw [hm0.not_ended] at hend_t; cases hend_t
        exact Or.inl ⟨hnm_l, hinc_l, hno_l⟩
  have noWireReceive : NoWireClose (toHostLog [ev1]) :=
    NoWireClose.conn (by intro _ equal; cases equal)
  have noWireReceive_nrc : NoRttClearLog (toHostLog [ev1]) :=
    NoRttClearLog.conn (by intro _ equal; cases equal)
  have noOpenReceive : NoActiveOpen (toHostLog [ev1]) :=
    NoActiveOpen.conn (by intro _ _ _ _ equal; cases equal)
  have noWireReport : NoWireClose (toHostLog [ev2]) :=
    NoWireClose.conn (by intro _ equal; cases equal)
  have noWireReport_nrc : NoRttClearLog (toHostLog [ev2]) :=
    NoRttClearLog.conn (by intro _ equal; cases equal)
  have noOpenReport : NoActiveOpen (toHostLog [ev2]) :=
    NoActiveOpen.conn (by intro _ _ _ _ equal; cases equal)
  have noWireClose : NoWireClose (toHostLog [ev1, ev2]) :=
    noWireReceive.appendCalls noWireReport
  have noWireClose_nrc : NoRttClearLog (toHostLog [ev1, ev2]) :=
    noWireReceive_nrc.appendCalls noWireReport_nrc
  have noActiveOpen : NoActiveOpen (toHostLog [ev1, ev2]) :=
    noOpenReceive.appendCalls noOpenReport
  exact ⟨⟨⟨hkept', hclk', hq', ⟨cs2, hR2, hRows', hNB', hDue'⟩,
    hrel.no_wire_close.appendCalls noWireClose, hrel.no_rtt_cleared.appendCalls noWireClose_nrc,
    hrel.open_first.appendCalls noActiveOpen⟩, hat', hot'⟩,
    cs2, hR2, hRows', hNB', hDue', fun n hne => by simp [cs2, cs1, hne]⟩

#print axioms arrive_reset_step_with
end TcpLayerTopDataArriveRst
