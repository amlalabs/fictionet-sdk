import TcpLayer.Lemmas.Close.Abort.Steps
import FictionetLayerTcp
import TcpLayer.Lemmas.Close.Spec.SlotEnds
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.RowsInvKeep
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Close.Abort.Helpers
import TcpLayer.Lemmas.Close.Frame
import TcpLayer.Lemmas.Close.Helpers.OnTimeOfCloseAbortStep
import TcpLayer.Lemmas.Close.Helpers.SlotWfOtherSlot
import TcpLayer.Lemmas.Close.Log
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Handshake.Reclaim.AgreedOkSnocClosed
import TcpLayer.Lemmas.Recoverable.Recoverable
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Effect.Conn.TimersNone

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopCloseLog TcpLayerTopCloseFrame TcpLayerTopCloseHelpers
open TcpLayerTopHandshakeReclaim

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseAbort

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

theorem call_abort_r1_cold_and_slot_wf
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {nm : fictionet_interface_streams.tcp.TcpName}
    {r r1 : conn.Conn Bf Rn} {X : U64}
    (hrows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hslI : SlotSome mem s nm.row r)
    (hr1_eq : r1 = { TcpLayerTopCloseSpec.abortedRow { ({ r with now := X } : conn.Conn Bf Rn) with reset := r1.reset } with
      send_buffer := { r.send_buffer with start := 0#usize, len := 0#usize },
      recv_buffer := { r.recv_buffer with start := 0#usize, len := 0#usize },
      early := { r.early with len := 0#usize, dropped := 0#u64 } }) :
    ColdMaskSound r1 ∧ ∀ cs' l', SlotWf laws config deviceMtu cs' l' nm.row r1 := by
  have hwfI := hrows.slot_wf nm.row r hslI
  have hst1 : r1.state = .Closed := by rw [hr1_eq]
  have htim1 : r1.timers = conn.Timers.NONE := by rw [hr1_eq]
  have hcm1 : r1.cold_mask = r.cold_mask &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW) := by rw [hr1_eq]
  refine ⟨?_, ?_⟩
  · have h0 := hrows.cold_mask_sound nm.row r hslI
    have hcd := coldMask_clear_deferred_iw r.cold_mask
    have htx_imp : coldTx r1 = true → coldTx r = true := by
      intro htx
      unfold coldTx at htx ⊢
      rw [hr1_eq] at htx
      simp only [Bool.false_and, Bool.or_false, Bool.or_eq_true] at htx ⊢
      rcases htx with ((((((((((((h|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))))))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
      · simp at h
      · exact Or.inr h
    have hrx_imp : coldRx r1 = true → coldRx r = true := by
      intro hrx; unfold coldRx at hrx ⊢; rw [hr1_eq] at hrx
      simp only [TcpLayerTopCloseSpec.reopenStateNoneVal, Bool.or_false, Bool.or_eq_true] at hrx ⊢
      rcases hrx with ((((((((h|h)|h)|h)|h)|h)|h)|h)|h)
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    exact ⟨(fun htx => by rw [hcm1]; exact hcd.2.1 (h0.1 (htx_imp htx))),
      (fun hrx => by rw [hcm1]; exact hcd.2.2 (h0.2 (hrx_imp hrx)))⟩
  · intro cs' l'
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hr1_eq]; exact ringWf_clear hwfI.recv_ring
    · rw [hr1_eq]; exact ringWf_clear hwfI.send_ring
    · rw [hr1_eq]; exact hwfI.recv_storage
    · rw [hr1_eq]; exact hwfI.send_storage
    · rw [hr1_eq]; exact hwfI.early_rows
    · rw [hr1_eq]; exact hwfI.sacked_rows
    · rw [hr1_eq]; exact hwfI.sack_board
    · rw [hr1_eq]
      exact TcpLayerSackInv.runs_clear_inv (runsLaw laws) r.early _ _ _ rfl
    · rw [hr1_eq]; exact hwfI.ack_delay_le
    · rw [hr1_eq]; exact hwfI.challenge_le
    · rw [hr1_eq]; exact hwfI.keep_alive_ms_ok
    · rw [hr1_eq]; exact hwfI.user_timeout_ms_ok
    · rw [hr1_eq]; exact hwfI.keep_alive_intvl_ms_ok
    · rw [hr1_eq]; exact hwfI.keep_alive_probes_ok
    · rw [hr1_eq]; exact hwfI.idle_off_iff
    · intro _
      refine ⟨?_, ?_, ?_⟩
      · have : r1.owes = TcpLayerTopCloseSpec.resetOwes r1.reset := by rw [hr1_eq]
        rw [this]; cases r1.reset <;> rfl
      · rw [htim1]; simp [conn.Timers.NONE_eq]
      · rw [hcm1]; exact (coldMask_clear_deferred_iw r.cold_mask).1
    · intro h; rw [hst1] at h; cases h
    · intro h; rw [hst1] at h; cases h
    · rw [hr1_eq]; exact FlightSlotWf.of_cleared _ _ _ _ _ _
    · rw [hr1_eq]; exact hwfI.initial_none
    · intro hlis; rw [hst1] at hlis; cases hlis

theorem call_abort_sends_host_queue
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {now now1 X : U64} {nm : fictionet_interface_streams.tcp.TcpName}
    {r r1 : conn.Conn Bf Rn} {t_rows : Rw} {b : Bool}
    {inc : Inc Msg} {tx : Tx} {more : SendMore}
    {w : U32} {tos' : U8} {ts_p : Bool} {ts_v ts_e : U32}
    (hq : HostQueueInv mem laws s l)
    (hslI : SlotSome mem s nm.row r)
    (hlive_nr : r.reset = conn.Reset.None)
    (hb_eq : b = s.reports_owed)
    (hr1_eq : r1 = { TcpLayerTopCloseSpec.abortedRow { ({ r with now := X } : conn.Conn Bf Rn) with reset := r1.reset } with
      send_buffer := { r.send_buffer with start := 0#usize, len := 0#usize },
      recv_buffer := { r.recv_buffer with start := 0#usize, len := 0#usize },
      early := { r.early with len := 0#usize, dropped := 0#u64 } })
    (hr1_rst : r1.reset = conn.Reset.Owed r.ends w tos' r.hop_limit ts_p ts_v ts_e)
    (hslotBack : ∀ j r', SlotSome mem ({ s with clock := now1, rows := t_rows, reports_owed := b } : Tcp M Bf Rn Rw Ow) j r' →
      (j = nm.row ∧ r' = r1) ∨ (j ≠ nm.row ∧ SlotSome mem s j r'))
    (hslotFwd_ne : ∀ j r0, j ≠ nm.row → SlotSome mem s j r0 →
      SlotSome mem ({ s with clock := now1, rows := t_rows, reports_owed := b } : Tcp M Bf Rn Rw Ow) j r0)
    (hslotI' : SlotSome mem ({ s with clock := now1, rows := t_rows, reports_owed := b } : Tcp M Bf Rn Rw Ow) nm.row r1)
    (hne_nmId : ∀ j (r0 : conn.Conn Bf Rn), j ≠ nm.row → slotRecordId j r0 ≠ slotRecordId nm.row r)
    (howed_item : OwedItemMatches (abortResetOwed r.ends w tos' r.hop_limit ts_p ts_v ts_e)
      (.conn inc.pair.localSocket.address inc.pair.remoteSocket.address tx more)) :
    HostQueueInv mem laws { s with clock := now1, rows := t_rows, reports_owed := b }
      (l ++ [.abortOwe ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) (slotRecordId nm.row r) inc.pair tx more]) := by
  let s' : Tcp M Bf Rn Rw Ow := { s with clock := now1, rows := t_rows, reports_owed := b }
  let t : Nat := (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now
  let es : List (CallsEv Msg) := [.abortOwe t (slotRecordId nm.row r) inc.pair tx more]
  obtain ⟨ost, host, hlen, hk1, hnd_ab, hab1, hab2⟩ := hq.owed_match
  obtain ⟨prs, hprs, hpnd, hp1, hp2⟩ := hq.pending_reports_match
  have host' : owedState (l ++ es) = some { ost with
      aborts := ost.aborts ++ [(slotRecordId nm.row r, .conn inc.pair.localSocket.address inc.pair.remoteSocket.address tx more)] } := by
    unfold owedState at host ⊢; rw [owedFrom_append, host]; rfl
  have hprs' : pendingReports (l ++ es) = some prs := by
    unfold pendingReports at hprs ⊢; rw [pendingReportsFrom_append, hprs]; rfl
  have hnot_in_ab : slotRecordId nm.row r ∉ ost.aborts.map Prod.fst := by
    intro hmem
    obtain ⟨⟨n0, en0⟩, hmem0, hn0⟩ := List.mem_map.mp hmem
    dsimp only at hn0; subst hn0
    obtain ⟨j, rj, ends, seqNo, tos0, hop0, tsp, tsv, tse, hslj, hidj, hrstj, -⟩ := hab1 (slotRecordId nm.row r) en0 hmem0
    by_cases hji : j = nm.row
    · subst hji
      obtain ⟨_, _, _, h1⟩ := hslj; obtain ⟨_, _, _, h2⟩ := hslI
      rw [h1] at h2; obtain rfl := Option.some.inj (Result.ok_injective h2)
      rw [hlive_nr] at hrstj; cases hrstj
    · exact hne_nmId j rj hji hidj
  have hst1 : r1.state = .Closed := by rw [hr1_eq]
  have hgen1 : r1.generation = r.generation := by rw [hr1_eq]
  have hrep_eq : r1.reports = r.reports := by rw [hr1_eq]
  refine {
    owed_match := ⟨_, host', hlen, hk1, ?_, ?_, ?_⟩
    deferred_rows_sync := fun ⟨j, r', hsl, hst, hcm⟩ => by
      rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
      · exact absurd hst1 hst
      · exact hq.deferred_rows_sync ⟨j, r', hsl0, hst, hcm⟩
    deferred_row_logged := fun j r' hsl hst hcm => by
      rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
      · exact absurd hst1 hst
      · exact List.mem_append_left _ (hq.deferred_row_logged j r' hsl0 hst hcm)
    deferred_tw_live := fun j r' hsl hst hcm => by
      rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
      · exact absurd hst1 hst
      · deferred_tw (hq.deferred_tw_live j r' hsl0 hst hcm)
    deferred_owed_imp := hq.deferred_owed_imp
    deferred_mask_bits := hq.deferred_mask_bits
    deferred_at_far := hq.deferred_at_far
    reports_owed_sound := fun hro j r' hsl => by
      rw [show s'.reports_owed = b from rfl, hb_eq] at hro
      rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
      · rw [hrep_eq]; exact hq.reports_owed_sound hro nm.row r hslI
      · exact hq.reports_owed_sound hro j r' hsl0
    advice_owed_sound := fun hao j r' hsl => by
      rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
      · rw [hr1_eq]; exact hq.advice_owed_sound hao nm.row r hslI
      · exact hq.advice_owed_sound hao j r' hsl0
    pending_reports_match := ⟨prs, hprs', hpnd, ?_, ?_⟩ }
  · rw [List.map_append, List.map_singleton, List.nodup_append]
    refine ⟨hnd_ab, List.nodup_singleton _, fun a ha b0 hb0 h => ?_⟩
    rw [List.mem_singleton] at hb0; subst hb0; subst h; exact hnot_in_ab ha
  · intro n0 en0 hmem
    rw [List.mem_append, List.mem_singleton] at hmem
    rcases hmem with h0 | h0
    · obtain ⟨j, rj, ends, seqNo, tos0, hop0, tsp, tsv, tse, hslj, hidj, hrstj, hm0⟩ := hab1 n0 en0 h0
      have hji : j ≠ nm.row := by
        rintro rfl
        obtain ⟨_, _, _, h1⟩ := hslj; obtain ⟨_, _, _, h2⟩ := hslI
        rw [h1] at h2; obtain rfl := Option.some.inj (Result.ok_injective h2)
        rw [hlive_nr] at hrstj; cases hrstj
      exact ⟨j, rj, ends, seqNo, tos0, hop0, tsp, tsv, tse, hslotFwd_ne j rj hji hslj, hidj, hrstj, hm0⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h0
      exact ⟨nm.row, r1, r.ends, w, tos', r.hop_limit, ts_p, ts_v, ts_e, hslotI',
        by show slotRecordId nm.row r1 = slotRecordId nm.row r; unfold slotRecordId; rw [hgen1], hr1_rst, howed_item⟩
  · intro j r' ends seqNo tos0 hop0 tsp tsv tse hsl hrst'
    rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨hji, hsl0⟩
    · rw [hr1_rst] at hrst'; cases hrst'
      have hrid1 : slotRecordId nm.row r' = slotRecordId nm.row r := by
        show slotRecordId nm.row r' = slotRecordId nm.row r; unfold slotRecordId; rw [hgen1]
      rw [hrid1]
      exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), howed_item⟩
    · obtain ⟨en0, hmem0, hm0⟩ := hab2 j r' ends seqNo tos0 hop0 tsp tsv tse hsl0 hrst'
      exact ⟨en0, List.mem_append_left _ hmem0, hm0⟩
  · intro j r' hsl
    rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
    · simp only [rowPendingReports, hrep_eq]; exact hp1 nm.row r hslI
    · exact hp1 j r' hsl0
  · intro n0 rr
    rw [hp2]
    constructor
    · rintro ⟨j, rj, hslj, hidj, hin⟩
      by_cases hji : j = nm.row
      · subst hji
        obtain ⟨_, _, _, h1⟩ := hslj; obtain ⟨_, _, _, h2⟩ := hslI
        rw [h1] at h2; obtain rfl := Option.some.inj (Result.ok_injective h2)
        exact ⟨nm.row, r1, hslotI', by unfold slotRecordId; rw [hgen1]; exact hidj,
          by simp only [rowPendingReports, hrep_eq]; exact hin⟩
      · exact ⟨j, rj, hslotFwd_ne j rj hji hslj, hidj, hin⟩
    · rintro ⟨j, r', hsl', hid', hin⟩
      rcases hslotBack j r' hsl' with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
      · exact ⟨nm.row, r, hslI, by unfold slotRecordId at hid' ⊢; rw [← hgen1]; exact hid',
          by simp only [rowPendingReports, hrep_eq] at hin; exact hin⟩
      · exact ⟨j, r', hsl0, hid', hin⟩

theorem call_abort_sends_finish
    {s : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv}
    {now now1 X : U64} {nm : fictionet_interface_streams.tcp.TcpName} {data : Slice U8}
    {r r1 : conn.Conn Bf Rn} {t_rows : Rw} {b : Bool}
    {pre : List (Inc Msg)} {inc inc2 inc3 : Inc Msg} {net : Network}
    {tx : Tx} {more : SendMore} {x1 x2 x3 : Tagged Msg}
    {w : U32} {tos' : U8} {ts_p : Bool} {ts_v ts_e : U32}
    (hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hrows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hnb : NotBeforeInv deviceMtu mem laws s cs l) (hdue : DueInv deviceMtu mem laws s cs l)
    (named : TcpLayerTopRowsInvPlus.abortSteps mem s nm data
      ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) (.Taken, []) =
        [.abortOwe ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
          (slotRecordId nm.row r) inc.pair tx more])
    (hslI : SlotSome mem s nm.row r)
    (hne_cl : r.state ≠ .Closed)
    (hlast : (cs (slotRecordId nm.row r)).getLast? = some inc)
    (hm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId nm.row r) r inc)
    (hcs_eq : cs (slotRecordId nm.row r) = pre ++ [inc])
    (hle : s.clock.val ≤ now1.val)
    (hset : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count t_rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows ∧
      ∀ j, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t_rows j =
        if j = nm.row then ok (some r1) else mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j)
    (hb_eq : b = s.reports_owed)
    (hr1_eq : r1 = { TcpLayerTopCloseSpec.abortedRow { ({ r with now := X } : conn.Conn Bf Rn) with reset := r1.reset } with
      send_buffer := { r.send_buffer with start := 0#usize, len := 0#usize },
      recv_buffer := { r.recv_buffer with start := 0#usize, len := 0#usize },
      early := { r.early with len := 0#usize, dropped := 0#u64 } })
    (hr1_rst : r1.reset = conn.Reset.Owed r.ends w tos' r.hop_limit ts_p ts_v ts_e)
    (hcm_r1 : ColdMaskSound r1)
    (hwf_r1 : ∀ cs' l', SlotWf laws config deviceMtu cs' l' nm.row r1)
    (hcall : (tcpHostApi mem).call s now (.Abort nm, data) =
      ok ((.Taken, []), { s with clock := now1, rows := t_rows, reports_owed := b }))
    (ht_eq : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now = now1.val)
    (hnet : network inc.pair = some net)
    (hslotBack : ∀ j r', SlotSome mem ({ s with clock := now1, rows := t_rows, reports_owed := b } : Tcp M Bf Rn Rw Ow) j r' →
      (j = nm.row ∧ r' = r1) ∨ (j ≠ nm.row ∧ SlotSome mem s j r'))
    (hslotFwd_ne : ∀ j r0, j ≠ nm.row → SlotSome mem s j r0 →
      SlotSome mem ({ s with clock := now1, rows := t_rows, reports_owed := b } : Tcp M Bf Rn Rw Ow) j r0)
    (hne_nmId : ∀ j (r0 : conn.Conn Bf Rn), j ≠ nm.row → slotRecordId j r0 ≠ slotRecordId nm.row r)
    (hinc3_pair : inc3.pair = inc.pair)
    (hinc3_agreed : inc3.agreed = inc.agreed)
    (hinc2_proto : inc2.proto = inc.proto ++ [.sent tx])
    (hinc3_proto : inc3.proto = inc2.proto ++ [.closed ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) .abort])
    (hend3 : ended inc3.proto = true) (gone3 : gaveUp inc3 = true) (begun3 : Begun inc3)
    (hno3_inc3 : NoPendingEndpointObligations tcpEndpointConfig inc3.agreed (entries inc3.log) inc3.start.isReopened (inc3.own.any Ev.isRebuilt))
    (htx_time : tx.t = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (logged_es : OnlyLogged ([x1, x2, x3].map (HostEv.conn (slotRecordId nm.row r))))
    (hopen_first_es : NoOpenOrTimer ([x1, x2, x3].map (HostEv.conn (slotRecordId nm.row r))))
    (hR3 : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (l ++ [.abortOwe ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) (slotRecordId nm.row r) inc.pair tx more])) cs' (tcpCookieTags cookieKey))
    (hhost_eq : toHostLog (l ++ [.abortOwe ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) (slotRecordId nm.row r) inc.pair tx more]) =
      toHostLog l ++ [x1, x2, x3].map (HostEv.conn (slotRecordId nm.row r)))
    (hkept' : Kept (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) tcpReading
      (l ++ [.abortOwe ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) (slotRecordId nm.row r) inc.pair tx more])
      (h ++ [.above (.call (.Abort nm, data)), .up (.answer (.Taken, []))]))
    (hlat' : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest
      (l ++ [.abortOwe ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) (slotRecordId nm.row r) inc.pair tx more]) =
      (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (hhost_le' : ∀ e ∈ toHostLog (l ++ [.abortOwe ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) (slotRecordId nm.row r) inc.pair tx more]),
      ∀ ta, e.time = some ta → ta ≤ now1.val)
    (hcs'_ne : ∀ n, n ≠ slotRecordId nm.row r → cs' n = cs n)
    (hcs'_nm : cs' (slotRecordId nm.row r) = pre ++ [inc3])
    (hall_syns' : ∀ n ∈ names (toHostLog (l ++ [.abortOwe ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) (slotRecordId nm.row r) inc.pair tx more])),
      ∀ c ∈ cs' n, TcpProtoSpec.crossingSyns c.proto = false →
      ∀ s1 ∈ TcpProtoSpec.ourSyns c.proto, ∀ s2 ∈ TcpProtoSpec.ourSyns c.proto,
        s1.wsValues.isEmpty = s2.wsValues.isEmpty)
    (hactBack : ∀ j r' c, ActiveRowInc deviceMtu mem laws { s with clock := now1, rows := t_rows, reports_owed := b } cs'
      (l ++ [.abortOwe ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) (slotRecordId nm.row r) inc.pair tx more]) j r' c →
      j ≠ nm.row ∧ ActiveRowInc deviceMtu mem laws s cs l j r' c)
    (hreop' : ∀ n ∈ names (toHostLog (l ++ [.abortOwe ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) (slotRecordId nm.row r) inc.pair tx more])),
      ∀ c ∈ cs' n, ∀ y m, (c.start = .reopened ∧
        c.carried.getLast? = some (.entry (.received y m))) →
        y.d.queued = [] ∧ y.seg.header.flags.fin = false)
    (hclk' : ClockInv mem laws config.receive_bytes key cookieKey deviceMtu { s with clock := now1, rows := t_rows, reports_owed := b }
      (l ++ [.abortOwe ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) (slotRecordId nm.row r) inc.pair tx more]))
    (hq' : HostQueueInv mem laws { s with clock := now1, rows := t_rows, reports_owed := b }
      (l ++ [.abortOwe ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) (slotRecordId nm.row r) inc.pair tx more]))
    (hls' : ∀ n ∈ names (toHostLog (l ++ [.abortOwe ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) (slotRecordId nm.row r) inc.pair tx more])),
      ∀ c ∈ cs' n, nextStart c.toConn = .listen → proj (entries (startPrefix c.agreed c.log)) = [])
    (complete : TcpLayerTopFrameToListen.HandOffsComplete
      (toHostLog (l ++ [.abortOwe ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) (slotRecordId nm.row r) inc.pair tx more])))
    (recipient : ∀ j rr c, ActiveRowInc deviceMtu mem laws { s with clock := now1, rows := t_rows, reports_owed := b } cs'
      (l ++ [.abortOwe ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) (slotRecordId nm.row r) inc.pair tx more]) j rr c →
      rr.reopen.from_tw = true →
      hostHandedOff (toHostLog (l ++ [.abortOwe ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) (slotRecordId nm.row r) inc.pair tx more])) cs' (slotRecordId j rr) c = true)
    (floor : HandoffIsnFloor deviceMtu mem laws { s with clock := now1, rows := t_rows, reports_owed := b } cs'
      (l ++ [.abortOwe ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) (slotRecordId nm.row r) inc.pair tx more])) :
    TcpLayerTopRowsInvPlus.CallStepsRecords mem laws config key cookieKey deviceMtu s cs l h now (.Abort nm, data)
      (TcpLayerTopRowsInvPlus.abortSteps mem s nm data) := by
  let nmId := slotRecordId nm.row r
  let s' : Tcp M Bf Rn Rw Ow := { s with clock := now1, rows := t_rows, reports_owed := b }
  let t : Nat := (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now
  let es : List (CallsEv Msg) := [.abortOwe t nmId inc.pair tx more]
  have hc := hrel.clock_inv
  have hwfI := hrows.slot_wf nm.row r hslI
  have hst1 : r1.state = .Closed := by rw [hr1_eq]
  have htim1 : r1.timers = conn.Timers.NONE := by rw [hr1_eq]
  have hrows' : RowsInv mem laws config key cookieKey deviceMtu s' cs' (l ++ es) :=
    (hrows.keep (complete := complete) (recipient := recipient) (floor := floor)
      (paws := hrows.paws_used.last (names_back_of_conns hhost_eq hm.in_names) hcs_eq hcs'_nm
        (fun n ne _ => hcs'_ne n ne) hinc3_agreed)
      (sends := TcpLayerTopFrameSends.sendsCovered_step (added := [.sent tx, .closed t .abort])
        hrows.sends_covered hR3 hm hne_cl (names_back_of_conns hhost_eq hm.in_names) hcs_eq hcs'_nm
        (fun n ne _ => hcs'_ne n ne) hinc3_agreed
        (by rw [hinc3_proto, hinc2_proto, List.append_assoc]; rfl))
      (firsts := hrows.first_values.sends (added := [.sent tx, .closed t .abort])
        (names_back_of_conns hhost_eq hm.in_names) hcs_eq hcs'_nm (fun n ne _ => hcs'_ne n ne) hinc3_agreed
        (by rw [hinc3_proto, hinc2_proto, List.append_assoc]; rfl)) (names_back_of_conns hhost_eq hm.in_names)
    {
      count_ok := by obtain ⟨n, hn, hle0⟩ := hrows.count_ok; exact ⟨n, by rw [show s'.rows = t_rows from rfl, hset.1]; exact hn, hle0⟩
      rows := fun j r' hsl => by
        rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
        · exact
            { cold_mask_sound := hcm_r1
              live_no_reset := fun hst => absurd hst1 hst
              live_no_close_report := fun hst => absurd hst1 hst
              est_fin_none := fun established => by rw [hst1] at established; cases established
              est_recv_fin := fun established => by rw [hst1] at established; cases established
              closed_fin_none := fun _ => by rw [hr1_eq]
              iss_lt := by rw [hr1_eq]; exact hrows.iss_lt nm.row r hslI
              rx_shift_eq := by rw [hr1_eq]; exact hrows.rx_shift_eq nm.row r hslI
              retrans_limits_wf := by rw [hr1_eq]; exact hrows.retrans_limits_wf nm.row r hslI
              next_rtt_default := by rw [hr1_eq]; exact hrows.next_rtt_default nm.row r hslI
              syn_una_iss_sync := fun hft' => by rw [hst1] at hft'; exact False.elim hft'
              ts_offset_sync := fun hft' => by rw [hst1] at hft'; exact False.elim hft'
              receive_shift_sync := fun hft' => by rw [hst1] at hft'; exact False.elim hft'
              pre_sync_clean := by
                refine ⟨fun _ => ?_, (fun h0 => by rw [hst1] at h0; cases h0), (fun h0 => by rw [hst1] at h0; cases h0)⟩
                rw [hr1_eq]
                cases hst_r : r.state with
                | Closed => exact absurd hst_r hne_cl
                | Listen => exact ((hrows.pre_sync_clean nm.row r hslI).2.1 hst_r).2.2.2
                | SynSent | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck | TimeWait =>
                  exact (hwfI.connected (by simp [HasFourTuple, hst_r])).window_limit
              send_max_le_buf := fun hft => by rw [hst1] at hft; exact False.elim hft }
        · exact hrows.rows j r' hsl0
      reopen_no_syn_data := hreop'
      all_syns_ws := hall_syns'
      listen_start_clean := hls'
      slot_wf := fun j r' hsl => by
        rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨hji, hsl0⟩
        · exact hwf_r1 cs' (l ++ es)
        · exact slotWf_other_slot hji (fun _ _ => hne_nmId j r' hji) hcs'_ne hhost_eq
            (hne_nmId j r' hji) (hrows.slot_wf j r' hsl0)
      closed_inc_ended := fun n hn c hc' hnot => by
        have hn0 : n ∈ names (toHostLog l) := by
          rw [hhost_eq, TcpLayerTopRecoverable.names_append] at hn
          rcases List.mem_append.mp hn with h0 | h0
          · exact h0
          · simp [names] at h0; rw [h0]; exact hm.in_names
        by_cases hself : n = nmId ∧ c = inc3
        · obtain ⟨rfl, rfl⟩ := hself
          refine TcpLayerTopTimersTickLogParts.ClosedIncOk.of_ended hend3 (by rw [hinc3_pair]; exact hnet)
            (by rw [hinc3_proto, hinc3_agreed]; exact owedReplies_snoc_closed _ _ t .abort)
            (by rw [hinc3_proto, hinc3_agreed]; exact pendingAbort_snoc_closed _ _ t .abort)
            hno3_inc3 (fun hrec' =>
            closed_inc_ack_of_recoverable hR3 (hreop' nmId hn) (hls' nmId hn)
              (hall_syns' nmId hn c hc') (by rw [hlat', ht_eq]; exact hhost_le') hrec' hn hc' hend3)
        · have hc0 : c ∈ cs n := by
            by_cases hnn : n = nmId
            · subst hnn; rw [hcs'_nm, List.mem_append, List.mem_singleton] at hc'
              rcases hc' with hpre | rfl
              · rw [hcs_eq]; exact List.mem_append_left _ hpre
              · exact absurd ⟨rfl, rfl⟩ hself
            · rwa [hcs'_ne n hnn] at hc'
          have hnot0 : ¬ ActiveRowOwns deviceMtu mem laws s l n c := by
            rintro ⟨j, rj, hslj, hstj, hidj, hrmij⟩
            by_cases hji : j = nm.row
            · subst hji
              obtain ⟨_, _, _, h1⟩ := hslj; obtain ⟨_, _, _, h2⟩ := hslI
              rw [h1] at h2; obtain rfl := Option.some.inj (Result.ok_injective h2)
              subst hidj
              rw [hcs'_nm, List.mem_append, List.mem_singleton] at hc'
              rcases hc' with hpre | rfl
              · have he := ended_pre_of_linked none pre inc (by rw [← hcs_eq]; exact (hreads.1 nmId hm.in_names).2.1) c hpre
                rw [hrmij.not_ended] at he; cases he
              · exact hself ⟨rfl, rfl⟩
            · exact hnot ⟨j, rj, hslotFwd_ne j rj hji hslj, hstj, hidj,
                rmi_other_slot (by rw [← hidj]; exact hne_nmId j rj hji) hhost_eq hrmij⟩
          obtain ⟨hend0, hpack, _⟩ := hrows.closed_inc_ended n hn0 c hc0 hnot0
          exact ⟨hend0, hpack, fun hrec' =>
            closed_inc_ack_of_recoverable hR3 (hreop' n hn) (hls' n hn)
              (hall_syns' n hn c hc') (by rw [hlat', ht_eq]; exact hhost_le') hrec' hn hc' hend0⟩
      unique_tcb := fun j1 j2 r1' r2' hj12 hs1 hs2 hf1 hf2 => by
        rcases hslotBack j1 r1' hs1 with ⟨rfl, rfl⟩ | ⟨_, hs10⟩
        · rw [hst1] at hf1; cases hf1
        · rcases hslotBack j2 r2' hs2 with ⟨rfl, rfl⟩ | ⟨_, hs20⟩
          · rw [hst1] at hf2; cases hf2
          · exact hrows.unique_tcb j1 j2 r1' r2' hj12 hs10 hs20 hf1 hf2
      reopen_saved_sync := fun j r' c hact hftw => by
        obtain ⟨hji, ha0⟩ := hactBack j r' c hact
        exact hrows.reopen_saved_sync j r' c ha0 hftw })
  have hnbdue : NotBeforeInv deviceMtu mem laws s' cs' (l ++ es) ∧ DueInv deviceMtu mem laws s' cs' (l ++ es) := by
    constructor
    · exact {
        rto_floor := fun j r' c hact hne0 => hnb.rto_floor j r' c (hactBack j r' c hact).2 hne0
        persist_floor := fun j r' c hact hne0 => hnb.persist_floor j r' c (hactBack j r' c hact).2 hne0
        persist_at_una := fun j r' c hact =>
          (hnb.persist_at_una j r' c (hactBack j r' c hact).2).clock_mono hle
        time_wait_exact := fun j r' c hact htw => hnb.time_wait_exact j r' c (hactBack j r' c hact).2 htw
        time_wait_only := fun j r' hsl hntw => by
          rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
          · exact ⟨by rw [htim1]; simp [conn.Timers.NONE_eq], by rw [hr1_eq]⟩
          · exact hnb.time_wait_only j r' hsl0 hntw
        user_timeout_valid := fun j r' hsl hut_ne => by
          rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
          · rw [hr1_eq] at hut_ne; exact absurd rfl hut_ne
          · exact hnb.user_timeout_valid j r' hsl0 hut_ne
        idle_positive_and_eligible := fun j r' hsl hne0 => by
          rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
          · rw [htim1] at hne0; exact absurd (by simp [conn.Timers.NONE_eq]) hne0
          · exact hnb.idle_positive_and_eligible j r' hsl0 hne0
        idle_deadlines_exact := fun j r' hsl => by
          rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
          · exact closed_idle_deadlines_exact hst1 htim1 (by rw [hr1_eq]) (by rw [hr1_eq]) (by rw [hr1_eq])
          · exact hnb.idle_deadlines_exact j r' hsl0
        rtt_min_floor := fun j r' hsl => by
          rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
          · rw [hr1_eq]; exact hnb.rtt_min_floor nm.row r hslI
          · exact hnb.rtt_min_floor j r' hsl0
        timers_wake_eq := fun j r' hsl => by
          rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
          · rw [htim1]; exact timers_none_wake_eq
          · exact hnb.timers_wake_eq j r' hsl0 }
    · refine {
        owed_conn_replies := fun j r' c hact ho =>
          owedHeld_mono (hdue.owed_conn_replies j r' c (hactBack j r' c hact).2 ho) hle
        active_open_syn_due := fun j r' c hact hst hni =>
          (hdue.active_open_syn_due j r' c (hactBack j r' c hact).2 hst hni).imp id (fun h2 => ⟨h2.1, h2.2.imp id (fun h3 => by change seq.FAR.val ≤ now1.val + _; omega)⟩)
        fin_queued_ready := fun j r' c hact h1 h2 h3 hfree =>
          hdue.fin_queued_ready j r' c (hactBack j r' c hact).2 h1 h2 h3 hfree
        text_kept := fun j r' c hact =>
          hdue.text_kept j r' c (hactBack j r' c hact).2
        resend_kept := fun j r' c hact =>
          (hdue.resend_kept j r' c (hactBack j r' c hact).2).mono hle
        ack_deadline_armed := fun j r' c idx rx hact hrx hna hno => by
          obtain ⟨h1, h2, h3, hdisj⟩ := hdue.ack_deadline_armed j r' c idx rx (hactBack j r' c hact).2 hrx hna hno
          refine ⟨h1, h2, h3, ?_⟩
          rcases hdisj with h | ⟨a, b, hd⟩ | h
          · exact Or.inl h
          · exact Or.inr (Or.inl ⟨a, b, hd.imp (ackDeferredBelow_mono (fun _ _ hx => List.mem_append_left _ hx)) (fun h0 => Nat.le_trans h0 hle)⟩)
          · exact Or.inr (Or.inr h)
        unacked_rto_armed := fun j r' c t0 hact heo => by
          obtain ⟨h1, hdisj⟩ := hdue.unacked_rto_armed j r' c t0 (hactBack j r' c hact).2 heo
          refine ⟨h1, ?_⟩
          rcases hdisj with h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (h.clock_mono (by show s.clock.val ≤ now1.val; omega)))
        unacked_retransmit_armed := fun j r' c hact hlt => by
          rcases hdue.unacked_retransmit_armed j r' c (hactBack j r' c hact).2 hlt with h0 | h0 | h0
          · exact Or.inl h0
          · exact Or.inr (Or.inl (h0.clock_mono (by show s.clock.val ≤ now1.val; omega)))
          · exact Or.inr (Or.inr h0)
        zwp_armed := fun j r' c b0 hact hpw hlen0 => by
          obtain ⟨h1, h2⟩ := hdue.zwp_armed j r' c b0 (hactBack j r' c hact).2 hpw hlen0
          refine ⟨fun h => ?_, fun h => ?_⟩
          · rcases h1 h with h0 | h0 | hrt_zwp | h0
            · exact Or.inl h0
            · exact Or.inr (Or.inl h0)
            · exact Or.inr (Or.inr (Or.inl hrt_zwp))
            · exact Or.inr (Or.inr (Or.inr (h0.clock_mono (by show s.clock.val ≤ now1.val; omega))))
          · rcases h2 h with h0 | h0 | h0
            · exact Or.inl h0
            · exact Or.inr (Or.inl h0)
            · exact Or.inr (Or.inr (h0.clock_mono (by show s.clock.val ≤ now1.val; omega)))
        window_waits := fun j r' c hact =>
          hdue.window_waits j r' c (hactBack j r' c hact).2
        fin_queued_progress := fun j r' c hact hfq => by
          rcases hdue.fin_queued_progress j r' c (hactBack j r' c hact).2 hfq with h | h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr (by change seq.FAR.val ≤ now1.val + _; omega)))
        unsent_progress := fun j r' c hact hft hne hbuf huna => by
          rcases hdue.unsent_progress j r' c (hactBack j r' c hact).2 hft hne hbuf huna with h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (by change seq.FAR.val ≤ now1.val + _; omega))
        pending_reset_tracked := fun j r' hsl hrst' => by
          rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
          · rw [hr1_eq, hr1_rst]; rfl
          · exact hdue.pending_reset_tracked j r' hsl0 hrst'
        pending_report_pullable := fun j r' c hact hnp => by
          obtain ⟨h1, h2⟩ := hdue.pending_report_pullable j r' c (hactBack j r' c hact).2 hnp
          exact ⟨h1, by rw [show s'.reports_owed = b from rfl, hb_eq]; exact h2⟩ }
  have hrel' : TcpTopRel mem laws config key cookieKey deviceMtu s' (l ++ es)
      (h ++ [.above (.call (.Abort nm, data)), .up (.answer (.Taken, []))]) := by
    refine
      { kept := hkept'
        clock_inv := hclk'
        host_queue := hq'
        witness := ⟨cs', hR3, hrows', hnbdue.1, hnbdue.2⟩
        only_logged := by
          rw [hhost_eq]
          exact hrel.only_logged.append logged_es
        opened := by
          rw [hhost_eq]
          exact hrel.opened.append hopen_first_es }
  have hrecs : TcpLayerTopRowsInvPlus.RecordsInv deviceMtu laws s cs →
      TcpLayerTopRowsInvPlus.RecordsInv deviceMtu laws s' cs' := by
    intro hrec
    obtain ⟨hcnt1, hrowsI⟩ := hset
    exact TcpLayerTopRowsInvPlus.recordsInv_gone (row' := r1) hrec hcnt1
      (fun j hj => (hrowsI j).trans (ite_eq_right hj)) hslI
      ((hrowsI nm.row).trans (ite_eq_left rfl)) (by rw [hst1]; exact id) hcs'_ne
      (fun _ => by
        rw [show slotRecordId nm.row r1 = slotRecordId nm.row r by rw [hr1_eq]; rfl, hcs'_nm]
        exact RowEnd.of_dropped gone3 (by rw [hr1_eq]) (by rw [hr1_eq])
          (by rw [hr1_eq]; exact hm.release_orphaned.2)
          (TcpLayerTopTimersTickCloseEnd.nextStart_closed hinc3_proto (by decide) (by decide)) begun3)
  refine ⟨(.Taken, []), s', es, named.symm, hcall, hrel', ?_, ?_, cs', hR3, hrows', hnbdue.1, hnbdue.2, hrecs⟩
  · intro e he t0 ht0
    rw [List.mem_singleton] at he; subst he; cases ht0; rfl
  · exact onTime_of_close_abort_step hc hreads hrows hclk' hq' hR3 hrows'
      (by change s.clock.val ≤ t; dsimp only [t]; rw [ht_eq]; exact hle)
      (by change s'.clock.val ≤ t; dsimp only [t]; rw [ht_eq])
      ⟨hslI, hne_cl, hlast, hm⟩ hcs_eq hcs'_nm hcs'_ne
      (fun n hn => by
        rw [hhost_eq, TcpLayerTopRecoverable.names_append] at hn
        rcases List.mem_append.mp hn with h0 | h0
        · exact h0
        · simp [names] at h0; rw [h0]; exact hm.in_names)
      hinc3_agreed (fun j r' c hact => Or.inr ⟨(hactBack j r' c hact).1, hne_nmId j r' (hactBack j r' c hact).1, (hactBack j r' c hact).2⟩)
      (Or.inr ⟨[.sent tx, .closed t .abort], (by rw [hinc3_proto, hinc2_proto, List.append_assoc]; rfl),
        (fun e he rx h => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl <;> cases h),
        (fun e he => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl
          · exact htx_time
          · rfl),
        List.cons_ne_nil _ _, hend3⟩)
      (by simp [es])

end TcpLayerTopCloseAbort
