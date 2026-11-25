import TcpLayerTopAssembly
import TcpLayerTopDataUserHelpers

/-! # Phase 2 `call_receive` (`Tcp.host_call` on `TcpHostCall.Receive`)

Proves `Phase2Data.call_receive`: for every state `(s, l, h)` satisfying
`TcpTopRel`, every timestamp `now`, every handle `nm`, `data`, `out`,
`tcpHostApi.call s now (.Receive nm, data, out)` succeeds and preserves
`TcpTopRel`, `At`, and `OnTime`:
* Missing slot / stale generation / `Closed`: logs `.hostRefused t ask .connectionDoesNotExist`.
* Live row closing refusal (`row.recv.fin = true` with either `row.send.fin ≠ .None`
  or `row.recv.buffer.len = 0`): logs `.host (.conn (tcpNameId nm) ⟨none, none, .entry (.refused t (.receive []) .connectionClosing)⟩)`.
* Live row data delivery (`Received n`, `n = min out.length row.recv.buffer.len`):
  copies `n` octets from `row.recv.buffer` into `out`, consumes `n` octets via
  `user.Conn.consume`, preserves `recv_buf_bytes`, `recv_early_bytes` (modular
  `start + len` invariance), `RunsInv`, `urgent_signaled`/`consumed`, and
  `ColdMaskSound`, and logs `.host (.conn (tcpNameId nm) ⟨none, none, .entry (.user t (.receive (tcpOcts (out'.val.take n.val))))⟩)`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopDataRing TcpLayerTopDataUser
open TcpLayerTopDataRfc TcpLayerTopDataKept TcpLayerTopDataRelOnTime
open TcpLayerTopDataUserHelpers

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataRecv

/-- Phase 2 `call_receive`: `Tcp.host_call` on `TcpHostCall.Receive nm`. -/
theorem call_receive {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (nm : fictionet_interface_streams.tcp.TcpName)
    (data out : Slice U8)
    (hrel : TcpTopRel mem laws config key s l h) :
    CallObl mem laws config key s l h now (.Receive nm, data, out) := by
  let r := tcpHostForm config.receive_bytes key
  let t := r.clock l now
  let q : HostQ := (.Receive nm, data, out)
  obtain ⟨cs, hreads, hrows, hnb, hdue⟩ := hrel.witness
  -- Step 1: `Tcp.step_clock`
  have ⟨hstep_clk, hnow1_val, hs1_eq⟩ := tcp_step_clock_spec mem s now
  set now1 : U64 := if now > s.clock then now else s.clock
  set s1 : Tcp M Bf Rn Rw Ow := if now > s.clock then { s with clock := now } else s
  have ht_eq : now1.val = t := by
    rw [hnow1_val, hrel.clock_inv.clock_eq]; rfl
  have hs1_rows : s1.rows = s.rows := by rw [hs1_eq]
  have hs1_clk : s1.clock = now1 := by rw [hs1_eq]
  have hs1_owed : s1.owed = s.owed := by rw [hs1_eq]
  have hs1_start : s1.owed_start = s.owed_start := by rw [hs1_eq]
  have hs1_len : s1.owed_len = s.owed_len := by rw [hs1_eq]
  have hs1_key : s1.key = s.key := by rw [hs1_eq]
  have hs1_turn : s1.turn = s.turn := by rw [hs1_eq]
  have hs1_rep : s1.reports_owed = s.reports_owed := by rw [hs1_eq]
  have hs1_dm : s1.deferred_mask = s.deferred_mask := by rw [hs1_eq]
  have hs1_da : s1.deferred_at = s.deferred_at := by rw [hs1_eq]
  -- Step 2: `Tcp.host_receive`
  have hcnt_ex : ∃ n, mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows = ok n :=
    let ⟨n, hc, _⟩ := hrows.count_ok; ⟨n, hc⟩
  have hwf_recv : ∀ row, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s1.rows nm.row = ok (some row) →
      RingWf (bufLaw laws) row.recv.buffer ∧
      (row.state ≠ .Closed → row.recv.edge.val - row.recv.next.val ≤ 1073741824) := by
    intro row hr
    rw [hs1_rows] at hr
    have hslot := slotSome_of_row_some laws hcnt_ex hr
    refine ⟨(hrows.slot_wf nm.row row hslot).1, fun hne => ?_⟩
    cases hst : row.state with
    | Closed => exact absurd hst hne
    | Listen => exact (hrows.pre_sync_clean nm.row row hslot).2.1 hst |>.2.2.2
    | SynSent | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck | TimeWait =>
      have hft : HasFourTuple row.state := by simp [HasFourTuple, hst]
      exact ((hrows.slot_wf nm.row row hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨ans, s2, out', hrecv, h2_clk, h2_owed, h2_start, h2_len, h2_key, h2_turn, h2_rep,
    h2_dm, h2_da, h2_cnt, hout'_len, h2_other, h2_none, h2_some⟩ :=
    tcp_host_receive_spec mem laws s1 now1 nm out hwf_recv
  have hcall_ok : (tcpHostApi mem).call s now q = ok ((ans, out'), s2) := by
    simp only [tcpHostApi, Tcp.host_call, q, hstep_clk, bind_ok]
    change (do let (ans, s', out') ← Tcp.host_receive mem s1 now1 nm out; ok ((ans, out'), s')) = ok ((ans, out'), s2)
    rw [hrecv]; simp only [bind_ok]; rfl
  have h2_clk' : s2.clock = now1 := h2_clk.trans hs1_clk
  have h2_owed' : s2.owed = s.owed := h2_owed.trans hs1_owed
  have h2_start' : s2.owed_start = s.owed_start := h2_start.trans hs1_start
  have h2_len' : s2.owed_len = s.owed_len := h2_len.trans hs1_len
  have h2_key' : s2.key = s.key := h2_key.trans hs1_key
  have h2_turn' : s2.turn = s.turn := h2_turn.trans hs1_turn
  have h2_rep' : s2.reports_owed = s.reports_owed := h2_rep.trans hs1_rep
  have h2_dm' : s2.deferred_mask = s.deferred_mask := h2_dm.trans hs1_dm
  have h2_da' : s2.deferred_at = s.deferred_at := h2_da.trans hs1_da
  have h2_cnt' : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s2.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows := by
    rw [h2_cnt, hs1_rows]
  have h2_other' : ∀ i, i ≠ nm.row →
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s2.rows i =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows i := by
    intro i hi; rw [h2_other i hi, hs1_rows]
  have hask_recv : tcpReading.above (ups h) (.call q) = .call (tcpNameId nm) .receive := rfl
  obtain ⟨o, _, hrow_s, _⟩ := laws.rows.1 s.rows nm.row
  cases o with
  | none =>
    have ⟨hans, hs2_eq, hout_eq⟩ := h2_none (by rw [hs1_rows]; exact hrow_s)
    subst hans; subst out'
    have hrows_all : ∀ i, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s2.rows i =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows i := by
      intro i; rw [hs2_eq, hs1_rows]
    have ⟨hrel', hat', hot'⟩ := tcpTopRel_snoc_hostRefused hrel now now1 q
      .ConnectionDoesNotExist .connectionDoesNotExist out (tcpNameId nm) hnow1_val trivial
      ⟨_, hask_recv⟩ h2_clk' h2_owed' h2_start' h2_len' h2_key' h2_turn' h2_rep' h2_dm' h2_da'
      h2_cnt' (Or.inl hrows_all)
    exact ⟨(.Refused .ConnectionDoesNotExist, out), s2, _, hcall_ok, hrel', hat', hot'⟩
  | some row =>
    have hslot : SlotSome mem s nm.row row := slotSome_of_row_some laws hcnt_ex hrow_s
    obtain ⟨hgen_ne, hgen_eq⟩ := h2_some row (by rw [hs1_rows]; exact hrow_s)
    by_cases hg : row.generation = nm.generation
    · obtain ⟨hcl_br, hcl_both, hopen_br⟩ := hgen_eq hg
      set now' : U64 := if now1 > row.now then now1 else row.now
      set row0 : conn.Conn Bf Rn := { row with now := now' }
      by_cases hcl : row.state = .Closed
      · obtain ⟨hans, hout_eq, hrow'_at⟩ := hcl_br hcl
        subst hans; subst out'
        have hrows_cl : ∃ i0 row_cl, SlotSome mem s i0 row_cl ∧ row_cl.state = .Closed ∧
            (∀ i, i ≠ i0 → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s2.rows i =
              mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows i) ∧
            mem.fictionet_corelayerRowsSelf_RowsConnInst.row s2.rows i0 =
              ok (some { row_cl with now := if now1 > row_cl.now then now1 else row_cl.now }) :=
          ⟨nm.row, row, hslot, hcl, h2_other', hrow'_at⟩
        have ⟨hrel', hat', hot'⟩ := tcpTopRel_snoc_hostRefused hrel now now1 q
          .ConnectionDoesNotExist .connectionDoesNotExist out (tcpNameId nm) hnow1_val trivial
          ⟨_, hask_recv⟩ h2_clk' h2_owed' h2_start' h2_len' h2_key' h2_turn' h2_rep' h2_dm' h2_da'
          h2_cnt' (Or.inr hrows_cl)
        exact ⟨(.Refused .ConnectionDoesNotExist, out), s2, _, hcall_ok, hrel', hat', hot'⟩
      · -- Live non-Closed row (`row.state ≠ .Closed`)!
        have hwf0 := hrows.slot_wf nm.row row hslot
        have hrec_id : slotRecordId nm.row row = tcpNameId nm := by
          unfold slotRecordId tcpNameId; rw [hg]
        have hinc_ex : ∃ inc, (cs (tcpNameId nm)).getLast? = some inc ∧
            RowMatchesInc (bufLaw laws) (runsLaw laws) l (tcpNameId nm) row inc ∧
            row.generation.val > 0 := by
          cases hst : row.state with
          | Closed => exact absurd hst hcl
          | Listen =>
            obtain ⟨_, inc, hgl, hm, hgpos⟩ := hwf0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hst
            exact ⟨inc, by rw [← hrec_id]; exact hgl, by rw [← hrec_id]; exact hm, hgpos⟩
          | SynSent | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck | TimeWait =>
            have hft : HasFourTuple row.state := by simp [HasFourTuple, hst]
            obtain ⟨inc, hgl, hm, hgpos⟩ := (hwf0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
            exact ⟨inc, by rw [← hrec_id]; exact hgl, by rw [← hrec_id]; exact hm, hgpos⟩
        obtain ⟨last, hgl_last, hmatch0, hgen_pos⟩ := hinc_ex
        have hne_cs : cs (tcpNameId nm) ≠ [] := fun h0 => by rw [h0] at hgl_last; cases hgl_last
        obtain ⟨init, last_c, hsplit_c⟩ := (List.eq_nil_or_concat (cs (tcpNameId nm))).resolve_left hne_cs
        rw [List.concat_eq_append] at hsplit_c
        have hlast_eq : last_c = last := by
          rw [hsplit_c, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton] at hgl_last
          exact Option.some.inj hgl_last
        rw [hlast_eq] at hsplit_c
        have hlast_tr : ∀ net, network last.pair = some net →
            EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net 0 tcpEndpointConfig
              last.agreed (entries (last.carried ++ last.own)) (last.start == .reopened) := by
          intro net hnet
          have hok := (hreads.1 (tcpNameId nm) hmatch0.in_names).2.2.2.2.2.2.2.2 last (by rw [hsplit_c]; simp)
          obtain ⟨net0, hnet0, _, htr0⟩ := hok
          rw [hnet] at hnet0; obtain rfl := Option.some.inj hnet0; exact htr0
        have hlast_time : ∀ x ∈ entries (last.carried ++ last.own), x.time ≤ t := by
          intro x hx
          have h1 := inc_entries_time_le_of_host_le hreads hrel.clock_inv.host_time_le hmatch0.in_names
            last (by rw [hsplit_c]; simp) x hx
          rw [hrel.clock_inv.clock_eq] at h1
          exact Nat.le_trans h1 (latest_le_clock l now)
        have hnow_mono : row.now.val ≤ row0.now.val := by
          show row.now.val ≤ now'.val
          by_cases hgt : now1 > row.now
          · have : row.now.val < now1.val := hgt; simp [now', hgt]; omega
          · simp [now', hgt]
        -- Helper for the two `.Refused .ConnectionClosing` subcases
        have hrefused_closing :
            row.recv.fin = true →
            (row.send.fin ≠ .None ∨ row.recv.buffer.len.val = 0) →
            ans = .Refused .ConnectionClosing →
            out' = out →
            mem.fictionet_corelayerRowsSelf_RowsConnInst.row s2.rows nm.row = ok (some row0) →
            CallObl mem laws config key s l h now q := by
          intro hrf hor_cl hans hout_eq hrow'_at
          subst hans; subst out'
          have hnot_lis : row.state ≠ .Listen := by
            intro hlis; have := (hrows.pre_sync_clean nm.row row hslot).2.1 hlis |>.2.1; rw [hrf] at this; cases this
          have hnot_ss : row.state ≠ .SynSent := by
            intro hss; have := (hrows.pre_sync_clean nm.row row hslot).2.2 hss |>.1; rw [hrf] at this; cases this
          have hft : HasFourTuple row.state := by
            cases hst : row.state <;> first | exact absurd hst hcl | exact absurd hst hnot_lis | exact trivial
          let ent : Entry Msg := .refused t (.receive []) .connectionClosing
          have hent_du : IsDataUserEntry ent := Or.inr (Or.inr (Or.inr ⟨t, [], .connectionClosing, rfl⟩))
          let ev : CallsEv Msg := .host (.conn (tcpNameId nm) ⟨none, none, .entry ent⟩)
          let last' : Inc Msg := { last with own := last.own ++ [.entry ent] }
          have hmeta := dataUser_preserves_meta tcpEndpointConfig last.agreed (last.carried ++ last.own)
            (last.start == .reopened) hent_du
          have htr_ok : ∀ net, network last.pair = some net →
              EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net 0 tcpEndpointConfig
                last.agreed (entries (last.carried ++ last.own) ++ [ent]) (last.start == .reopened) := by
            intro net hnet
            refine endpointTraceUntimed_snoc_dataUser hent_du (hlast_tr net hnet)
              hmatch0.no_pending_obl hlast_time trivial trivial trivial ?_
            dsimp only [ent]
            obtain ⟨_, _, _, _, _, hpf⟩ := hmatch0.rcv_sync hft hnot_ss
            refine ⟨(hmatch0.live_sync hft).1, by show (peerFinSeq last.agreed last.proto).isSome = true; rw [hpf, hrf], ?_⟩
            rcases hor_cl with hfn | hlen0
            · exact Or.inr ((hmatch0.fin_called_iff hft).mp hfn)
            · left
              have hrb := (hmatch0.recv_buf_bytes hft hnot_ss).1
              show (receivedStream (entries last.log)).length = rcvdData last.agreed last.proto
              rw [hlen0] at hrb; omega
          have hmatch' : RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ [ev]) (tcpNameId nm) row0 last' := by
            have hlog0 : last.log = last.carried ++ last.own := rfl
            have hlog_eq : last'.log = last.log ++ [.entry ent] := by
              unfold Conn.log; simp [last', List.append_assoc]
            have hent_eq : entries last'.log = entries last.log ++ [ent] := by
              rw [hlog_eq, entries_snoc_entry]
            have hproto_eq : last'.proto = last.proto := by
              unfold Conn.proto; rw [hlog_eq]; exact hmeta.1
            have hto_snoc : toHostLog (l ++ [ev]) = toHostLog l ++ [.conn (tcpNameId nm) ⟨none, none, .entry ent⟩] := by
              rw [toHostLog_append]; rfl
            obtain ⟨hsync_set, hsync_cong, hsync_ecn, hsync_karn⟩ :=
              dataUser_preserves_sync (bufLaw laws) (runsLaw laws) hent_du hmatch0
                rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
            refine { hmatch0 with
              in_names := by rw [hto_snoc, names_append]; exact List.mem_append_left _ hmatch0.in_names
              not_ended := by rw [hproto_eq]; exact hmatch0.not_ended
              not_awaiting_rst := by rw [hproto_eq]; exact hmatch0.not_awaiting_rst
              not_pending_abort := by rw [hproto_eq]; exact hmatch0.not_pending_abort
              no_abort_call := by rw [hlog_eq]; exact hmeta.2.2.2.2.2.2.2.2.2.2.trans hmatch0.no_abort_call
              no_owed_rst := by rw [hproto_eq]; exact hmatch0.no_owed_rst
              no_pending_obl := by rw [hent_eq]; exact noPending_snoc_dataUser hent_du hmatch0.no_pending_obl
              phase_eq := by rw [hproto_eq]; exact hmatch0.phase_eq
              listening_eq := by rw [hlog_eq]; exact hmeta.2.2.2.2.2.2.1.trans hmatch0.listening_eq
              listen_sync := fun hst => absurd hst hnot_lis
              live_sync := fun hft' => by
                obtain ⟨a1, a2⟩ := hmatch0.live_sync hft'
                exact ⟨by rw [hlog_eq]; exact hmeta.2.2.2.2.2.2.2.2.1.trans a1,
                       by rw [hlog_eq]; exact hmeta.2.2.2.2.2.2.2.1.trans a2⟩
              state_sync := fun hft' => by rw [hproto_eq]; exact hmatch0.state_sync hft'
              fin_called_iff := fun hft' => by
                rw [hlog_eq, hlog0, hmeta.2.2.2.2.2.2.2.2.2.1]; exact hmatch0.fin_called_iff hft'
              fin_sent_iff := fun hft' => by rw [hproto_eq]; exact hmatch0.fin_sent_iff hft'
              snd_sync := fun hft' hlt => by rw [hproto_eq]; exact hmatch0.snd_sync hft' hlt
              unsent_syn_no_syns := fun hft' heq => by rw [hproto_eq]; exact hmatch0.unsent_syn_no_syns hft' heq
              rcv_sync := fun hft' hne => by rw [hproto_eq]; exact hmatch0.rcv_sync hft' hne
              our_syns_ws := by rw [hproto_eq]; exact hmatch0.our_syns_ws
              ts_sync := fun hft' hon tc htc => by
                rw [hproto_eq] at htc
                obtain ⟨t1, t2, t3, t4, t5, t6⟩ := hmatch0.ts_sync hft' hon tc htc
                exact ⟨t1, t2, t3, fun hf => Nat.lt_of_lt_of_le (t4 hf) (Nat.sub_le_sub_right hnow_mono _), t5, t6⟩
              settings_sync := hsync_set
              cong_sync := hsync_cong
              ecn_sync := hsync_ecn
              karn_sync := hsync_karn
              sent_before := fun hft' => by rw [hproto_eq]; exact hmatch0.sent_before hft'
              written_eq := fun hft' => by
                rw [hent_eq, written_snoc_nonSend _ (fun _ _ _ _ h => by dsimp only [ent] at h; cases h),
                    sentNew_snoc_dataUser _ _ hent_du]
                exact hmatch0.written_eq hft'
              send_buf_bytes := fun hft' => by
                rw [hent_eq, sendStream_snoc_nonSend _ (fun _ _ _ _ h => by dsimp only [ent] at h; cases h)]
                exact hmatch0.send_buf_bytes hft'
              recv_buf_bytes := fun hft' hne => by
                rw [hent_eq, hproto_eq, receivedStream_snoc_nonReceive _ (fun _ _ h => by dsimp only [ent] at h; cases h)]
                exact hmatch0.recv_buf_bytes hft' hne
              recv_early_bytes := fun hft' hne => by rw [hproto_eq]; exact hmatch0.recv_early_bytes hft' hne }
          obtain ⟨hallowed, hclock', hqueue', hreads', hrows', hnb', hdue', hot'⟩ :=
            live_dataUser_step_invs hrel.clock_inv hrel.host_queue hreads hrows hnb hdue
              now now1 nm row row0 init last ent hent_du hnow1_val rfl hslot hg hcl hsplit_c hmatch0
              h2_clk' h2_owed' h2_start' h2_len' h2_key' h2_turn' h2_rep' h2_dm' h2_da'
              h2_cnt' h2_other' hrow'_at
              rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl id id id rfl rfl rfl rfl rfl rfl
              (hnb.idle_deadlines_exact nm.row row hslot)
              (hnb.rtt_min_floor nm.row row hslot)
              (Nat.le_refl _)
              (fun x => Or.inl x)
              (hrows.cold_mask_sound nm.row row hslot)
              (hrows.rx_shift_eq nm.row row hslot)
              (hrows.pre_sync_clean nm.row row hslot)
              (hrows.send_max_le_buf nm.row row hslot)
              htr_ok hmatch' (by
                refine ⟨hwf0.1, hwf0.2.1, hwf0.2.2.1, hwf0.2.2.2.1, hwf0.2.2.2.2.1, hwf0.2.2.2.2.2.1,
                  hwf0.2.2.2.2.2.2.1, hwf0.2.2.2.2.2.2.2.1, hwf0.2.2.2.2.2.2.2.2.1, hwf0.2.2.2.2.2.2.2.2.2.1,
                  hwf0.2.2.2.2.2.2.2.2.2.2.1, hwf0.2.2.2.2.2.2.2.2.2.2.2.1, hwf0.2.2.2.2.2.2.2.2.2.2.2.2.1,
                  hwf0.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                  fun hst => absurd hst hnot_lis,
                  fun hft' => ?_⟩
                have hfw := hwf0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft'
                exact ⟨hfw.1, hfw.2.1, hfw.2.2.1, hfw.2.2.2.1, hfw.2.2.2.2.1, hfw.2.2.2.2.2.1,
                  hfw.2.2.2.2.2.2.1, hfw.2.2.2.2.2.2.2.1, hfw.2.2.2.2.2.2.2.2.1, hfw.2.2.2.2.2.2.2.2.2.1,
                  hfw.2.2.2.2.2.2.2.2.2.2.1, hfw.2.2.2.2.2.2.2.2.2.2.2.1, hfw.2.2.2.2.2.2.2.2.2.2.2.2.1,
                  hfw.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hfw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                  hfw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hfw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                  hfw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hfw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                  Nat.le_trans hfw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hnow_mono,
                  Nat.le_trans hfw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hnow_mono,
                  Nat.le_trans hfw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hnow_mono,
                  Nat.le_trans hfw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hnow_mono,
                  hfw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                  hfw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                  hfw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                  hgen_pos⟩)
          obtain ⟨hkept', hat'⟩ := kept_snoc_call_refused hrel.kept t q (tcpNameId nm)
            (.receive []) .ConnectionClosing .connectionClosing out trivial hask_recv hallowed
          exact ⟨(.Refused .ConnectionClosing, out), s2, [ev], hcall_ok,
            ⟨hkept', hclock', hqueue', ⟨_, hreads', hrows', hnb', hdue'⟩⟩, hat', hot'⟩
        -- Branch on `row.recv.fin` and `row.send.fin`
        by_cases hboth : row.recv.fin = true ∧ row.send.fin ≠ .None
        · obtain ⟨hans, hout_eq, hrow'_at⟩ := hcl_both hcl hboth.1 hboth.2
          exact hrefused_closing hboth.1 (Or.inl hboth.2) hans hout_eq hrow'_at
        · have hor_fin : row.recv.fin = false ∨ row.send.fin = .None := by
            by_cases hf : row.recv.fin = true
            · right; by_contra hne; exact hboth ⟨hf, hne⟩
            · left; exact Bool.eq_false_iff.mpr hf
          obtain ⟨hfin0_br, hready_br⟩ := hopen_br hcl hor_fin
          by_cases hfin0 : row.recv.buffer.len.val = 0 ∧ row.recv.fin = true
          · obtain ⟨hans, hout_eq, hrow'_at⟩ := hfin0_br hfin0.1 hfin0.2
            exact hrefused_closing hfin0.2 (Or.inr hfin0.1) hans hout_eq hrow'_at
          · have hready_cond : 0 < row.recv.buffer.len.val ∨ row.recv.fin = false := by
              by_cases hp : 0 < row.recv.buffer.len.val
              · exact Or.inl hp
              · right; by_contra hf
                exact hfin0 ⟨by omega, Bool.eq_true_of_not_eq_false hf⟩
            obtain ⟨n, row', hans, hnv, hout_take, hcons, hrow'_at⟩ := hready_br hready_cond
            subst hans
            have hwin_rx : row0.recv.edge.val - row0.recv.next.val ≤ 1073741824 :=
              (hwf_recv row (by rw [hs1_rows]; exact hrow_s)).2 hcl
            obtain ⟨row1, hcons1, hrow'_eq, hwf_rbuf', hst_rbuf', hlen_rbuf', hrb_drop', hdef',
              howes_mono, hack_mono⟩ :=
              user_consume_spec
                mem.coreconvertAsRefSelf_RunsSliceRunInst
                mem.coreconvertAsMutSelf_RunsSliceRunInst
                (bufLaw laws) row0 n hwf0.1 hwin_rx
            rw [hcons1] at hcons
            obtain rfl := TcpLayerArrive.ok_inj hcons
            obtain ⟨hcold', hstart_early, hurg0, hurg1, htsra'⟩ :=
              user_consume_urgent_and_cold _ _ (bufLaw laws) row0 row1 n hwf0.1 hcons1
                (hrows.cold_mask_sound nm.row row hslot)
            have hn_le_buf : n.val ≤ row.recv.buffer.len.val := by
              rw [hnv]; exact Nat.min_le_right _ _
            have hmin_n : min n.val row.recv.buffer.len.val = n.val := Nat.min_eq_left hn_le_buf
            have hlen_rbuf'' : row1.recv.buffer.len.val = row.recv.buffer.len.val - n.val := by
              rw [hlen_rbuf', hmin_n]
            let d : Bytes := tcpOcts (out'.val.take n.val)
            let ent : Entry Msg := .user t (.receive d)
            have hent_du : IsDataUserEntry ent := Or.inr (Or.inl ⟨t, d, rfl⟩)
            let ev : CallsEv Msg := .host (.conn (tcpNameId nm) ⟨none, none, .entry ent⟩)
            let last' : Inc Msg := { last with own := last.own ++ [.entry ent] }
            have hmeta := dataUser_preserves_meta tcpEndpointConfig last.agreed (last.carried ++ last.own)
              (last.start == .reopened) hent_du
            have hd_len : d.length = n.val := by
              dsimp only [d]; rw [tcpOcts_length, List.length_take]
              have hlen_out : out'.val.length = out.val.length := hout'_len
              rw [hlen_out, hnv]
              exact Nat.min_eq_left (Nat.min_le_left _ _)
            -- Field projections from `hrow'_eq`
            have hr_state : row1.state = row.state := by rw [hrow'_eq]
            have hr_gen : row1.generation = row.generation := by rw [hrow'_eq]
            have hr_ends : row1.ends = row.ends := by rw [hrow'_eq]
            have hr_bound : row1.bound = row.bound := by rw [hrow'_eq]
            have hr_timers : row1.timers = row.timers := by rw [hrow'_eq]
            have hr_reset : row1.reset = row.reset := by rw [hrow'_eq]
            have hr_reports : row1.reports = row.reports := by rw [hrow'_eq]
            have hr_now : row1.now = now' := by rw [hrow'_eq]
            have hr_send : row1.send = row.send := by rw [hrow'_eq]
            have hr_agreed : row1.agreed = row.agreed := by rw [hrow'_eq]
            have hr_rto : row1.rtt.rto = row.rtt.rto := by rw [hrow'_eq]
            have hr_rnext : row1.recv.next = row.recv.next := by rw [hrow'_eq]
            have hr_rirs : row1.recv.irs = row.recv.irs := by rw [hrow'_eq]
            have hr_redge : row1.recv.edge = row.recv.edge := by rw [hrow'_eq]
            have hr_rfin : row1.recv.fin = row.recv.fin := by rw [hrow'_eq]
            have hr_rearly : row1.recv.early = row.recv.early := by rw [hrow'_eq]
            -- Prove `EndpointTraceUntimed` on `entries last.log ++ [ent]`
            have htr_ok : ∀ net, network last.pair = some net →
                EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net 0 tcpEndpointConfig
                  last.agreed (entries (last.carried ++ last.own) ++ [ent]) (last.start == .reopened) := by
              intro net hnet
              have htr0 := hlast_tr net hnet
              refine endpointTraceUntimed_snoc_dataUser hent_du htr0 hmatch0.no_pending_obl
                hlast_time ?_ trivial ?_ trivial
              · -- `UserCallsStateOk` for `.receive d`
                by_cases hpre : row.state = .Listen ∨ row.state = .SynSent
                · rcases hpre with hlis | hss
                  · have hlive : connectionLive last.agreed (entries last.log) (last.start == .reopened) = true :=
                      connectionLive_of_listening (hmatch0.listen_sync hlis).2.1
                    have hps : peerSyn last.proto = none := by
                      have hph := hmatch0.phase_eq; unfold rowPhase at hph; rw [hlis] at hph
                      unfold phase at hph
                      cases hps0 : peerSyn last.proto with
                      | none => rfl
                      | some _ =>
                        have : (peerSyn last.proto).isSome = true := by rw [hps0]; rfl
                        cases h1 : established last.agreed last.proto <;> cases h2 : (ourFinSeq last.proto).isSome <;>
                          simp [h1, h2, this] at hph
                    exact ⟨hlive, Or.inl (by rw [peerFinSeq_none_of_peerSyn_none _ _ htr0.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2 hps]; rfl)⟩
                  · have hft : HasFourTuple row.state := by simp [HasFourTuple, hss]
                    have hps : peerSyn last.proto = none := by
                      have hph := hmatch0.phase_eq; unfold rowPhase at hph; rw [hss] at hph
                      unfold phase at hph
                      cases hps0 : peerSyn last.proto with
                      | none => rfl
                      | some _ =>
                        have : (peerSyn last.proto).isSome = true := by rw [hps0]; rfl
                        by_cases hlt : row.send.iss.val < row.send.max.val <;>
                          (simp only [hlt, ↓reduceIte] at hph;
                           cases h1 : established last.agreed last.proto <;> cases h2 : (ourFinSeq last.proto).isSome <;>
                             simp [h1, h2, this] at hph)
                    exact ⟨(hmatch0.live_sync hft).1, Or.inl (by rw [peerFinSeq_none_of_peerSyn_none _ _ htr0.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2 hps]; rfl)⟩
                · have hft : HasFourTuple row.state := by
                    cases hst : row.state <;>
                      first | exact absurd hst hcl | exact absurd (Or.inl hst) hpre | exact absurd (Or.inr hst) hpre | exact trivial
                  have hne_ss : row.state ≠ .SynSent := fun h => hpre (Or.inr h)
                  obtain ⟨_, _, _, _, _, hpf⟩ := hmatch0.rcv_sync hft hne_ss
                  refine ⟨(hmatch0.live_sync hft).1, ?_⟩
                  cases hrf : row.recv.fin with
                  | false =>
                    left
                    show (peerFinSeq last.agreed last.proto).isNone = true
                    rw [hrf] at hpf
                    cases hp : peerFinSeq last.agreed last.proto with
                    | none => rfl
                    | some _ => rw [hp] at hpf; cases hpf
                  | true =>
                    right
                    have hfn : row.send.fin = .None := hor_fin.resolve_left (by rw [hrf]; simp)
                    have hpos : 0 < row.recv.buffer.len.val := hready_cond.resolve_right (by rw [hrf]; simp)
                    have hnot_cl : ¬ (entries last.log).any Entry.closeCall = true :=
                      fun hc => (hmatch0.fin_called_iff hft).mpr hc hfn
                    have hrb := (hmatch0.recv_buf_bytes hft hne_ss).1
                    exact ⟨hnot_cl, by show (receivedStream (entries last.log)).length < rcvdData last.agreed last.proto; omega⟩
              · -- `ReceiveDataOk` for `.receive d`
                by_cases hpre : row.state = .Listen ∨ row.state = .SynSent
                · have hbuf0 : row.recv.buffer.len.val = 0 := by
                    rcases hpre with hlis | hss
                    · rw [(hrows.pre_sync_clean nm.row row hslot).2.1 hlis |>.2.2.1]; rfl
                    · rw [(hrows.pre_sync_clean nm.row row hslot).2.2 hss |>.2.1]; rfl
                  have hd0 : d.length = 0 := by omega
                  have hle_rd : (receivedStream (entries last.log)).length ≤ rcvdData last.agreed last.proto :=
                    receivedStream_le_rcvdData_of_trace htr0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                  exact ⟨by show (receivedStream (entries last.log)).length + d.length ≤ rcvdData last.agreed last.proto; omega, fun i hi => by omega⟩
                · have hft : HasFourTuple row.state := by
                    cases hst : row.state <;>
                      first | exact absurd hst hcl | exact absurd (Or.inl hst) hpre | exact absurd (Or.inr hst) hpre | exact trivial
                  have hne_ss : row.state ≠ .SynSent := fun h => hpre (Or.inr h)
                  obtain ⟨hrcvd_eq, _, _, hbytes⟩ := hmatch0.recv_buf_bytes hft hne_ss
                  refine ⟨by show (receivedStream (entries last.log)).length + d.length ≤ rcvdData last.agreed last.proto; omega, fun i hi => ?_⟩
                  have hi_n : i < n.val := by omega
                  have hi_buf : i < row.recv.buffer.len.val := by omega
                  have hdi : d.getD i 0 = ringByteAt (bufLaw laws) row.recv.buffer i := by
                    dsimp only [d]
                    rw [hout_take]
                    have hcap_pos : 0 < ((bufLaw laws).view row.recv.buffer.storage).length := by
                      have := hwf0.1.2.1; omega
                    have hrb_len : (ringBytes (bufLaw laws) row.recv.buffer).length = row.recv.buffer.len.val :=
                      ringSlice_length _ _ _ hcap_pos
                    have h1 := (ringByteAt_eq_of_ringBytes_getElem? (bufLaw laws) row.recv.buffer hwf0.1 hi_buf).2
                    rw [← h1, tcpOcts_getD _ _ (by rw [List.length_take, hrb_len]; omega),
                        tcpOcts_getD _ _ (by rw [hrb_len]; exact hi_buf),
                        List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                        List.getElem?_take_of_lt hi_n]
                  rw [hdi]
                  exact hbytes i hi_buf
            -- Prove `RowMatchesInc` for `(row1, last')`
            have hmatch' : RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ [ev]) (tcpNameId nm) row1 last' := by
              have hlog0 : last.log = last.carried ++ last.own := rfl
              have hlog_eq : last'.log = last.log ++ [.entry ent] := by
                unfold Conn.log; simp [last', List.append_assoc]
              have hent_eq : entries last'.log = entries last.log ++ [ent] := by
                rw [hlog_eq, entries_snoc_entry]
              have hproto_eq : last'.proto = last.proto := by
                unfold Conn.proto; rw [hlog_eq]; exact hmeta.1
              have hto_snoc : toHostLog (l ++ [ev]) = toHostLog l ++ [.conn (tcpNameId nm) ⟨none, none, .entry ent⟩] := by
                rw [toHostLog_append]; rfl
              obtain ⟨hsync_set, hsync_cong, hsync_ecn, hsync_karn⟩ :=
                dataUser_preserves_sync (bufLaw laws) (runsLaw laws) hent_du hmatch0
                  hr_state hr_ends hr_agreed
                  (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) hr_timers
                  (by rw [hr_send]) (by rw [hr_send])
                  (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) hr_reports
                  (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq])
              refine {
                in_names := by rw [hto_snoc, names_append]; exact List.mem_append_left _ hmatch0.in_names
                not_ended := by rw [hproto_eq]; exact hmatch0.not_ended
                not_awaiting_rst := by rw [hproto_eq]; exact hmatch0.not_awaiting_rst
                not_pending_abort := by rw [hproto_eq]; exact hmatch0.not_pending_abort
                no_abort_call := by rw [hlog_eq]; exact hmeta.2.2.2.2.2.2.2.2.2.2.trans hmatch0.no_abort_call
                no_owed_rst := by rw [hproto_eq]; exact hmatch0.no_owed_rst
                no_pending_obl := by rw [hent_eq]; exact noPending_snoc_dataUser hent_du hmatch0.no_pending_obl
                pair_eq := fun hft => by rw [hr_ends]; exact hmatch0.pair_eq (hr_state ▸ hft)
                phase_eq := by
                  rw [hproto_eq, hmatch0.phase_eq]
                  unfold rowPhase; rw [hr_state, hr_send]
                listening_eq := by rw [hlog_eq, hr_state]; exact hmeta.2.2.2.2.2.2.1.trans hmatch0.listening_eq
                listen_sync := fun hst => by
                  obtain ⟨a1, a2, a3⟩ := hmatch0.listen_sync (hr_state ▸ hst)
                  refine ⟨by rw [hlog_eq]; exact hmeta.2.2.2.2.2.2.2.1.trans a1,
                    by rw [hlog_eq]; exact hmeta.2.2.2.2.2.2.1.trans a2, ?_⟩
                  rw [hr_bound, hr_ends, hto_snoc, awaitsAt_snoc_nonOpen (tcpNameId nm) (tcpNameId nm) (toHostLog l) _ rfl]
                  exact a3
                live_sync := fun hft => by
                  obtain ⟨a1, a2⟩ := hmatch0.live_sync (hr_state ▸ hft)
                  exact ⟨by rw [hlog_eq]; exact hmeta.2.2.2.2.2.2.2.2.1.trans a1,
                         by rw [hlog_eq]; exact hmeta.2.2.2.2.2.2.2.1.trans a2⟩
                state_sync := fun hft => by rw [hproto_eq, hr_state]; exact hmatch0.state_sync (hr_state ▸ hft)
                fin_called_iff := fun hft => by
                  rw [hlog_eq, hlog0, hr_send, hmeta.2.2.2.2.2.2.2.2.2.1]; exact hmatch0.fin_called_iff (hr_state ▸ hft)
                fin_in_closing := fun hc => by rw [hr_send]; exact hmatch0.fin_in_closing (hr_state ▸ hc)
                fin_sent_iff := fun hft => by rw [hproto_eq, hr_send]; exact hmatch0.fin_sent_iff (hr_state ▸ hft)
                snd_sync := fun hft hlt => by rw [hproto_eq, hr_send]; exact hmatch0.snd_sync (hr_state ▸ hft) (hr_send ▸ hlt)
                unsent_syn_no_syns := fun hft heq => by
                  rw [hproto_eq]; exact hmatch0.unsent_syn_no_syns (hr_state ▸ hft) (hr_send ▸ heq)
                rcv_sync := fun hft hne => by
                  rw [hproto_eq, hr_rnext, hr_rfin]; exact hmatch0.rcv_sync (hr_state ▸ hft) (hr_state ▸ hne)
                agreed_sync := fun hft hne => by
                  rw [hr_agreed, hr_ends]; exact hmatch0.agreed_sync (hr_state ▸ hft) (hr_state ▸ hne)
                our_syns_ws := by rw [hproto_eq]; exact hmatch0.our_syns_ws
                ts_sync := fun hft hon tc htc => by
                  rw [hproto_eq] at htc
                  obtain ⟨t1, t2, t3, t4, t5, t6⟩ := hmatch0.ts_sync (hr_state ▸ hft) (hr_agreed ▸ hon) tc htc
                  rw [hr_rnext, hr_redge, htsra',
                      show row1.ts_recent = row.ts_recent from by rw [hrow'_eq],
                      show row1.last_ack_sent = row.last_ack_sent from by rw [hrow'_eq]]
                  exact ⟨t1, t2, t3, fun hf => Nat.lt_of_lt_of_le (t4 hf) (Nat.sub_le_sub_right (by rw [hr_now]; exact hnow_mono) _), t5, t6⟩
                settings_sync := hsync_set
                cong_sync := hsync_cong
                ecn_sync := hsync_ecn
                karn_sync := hsync_karn
                sent_before := fun hft => by
                  rw [hproto_eq, hr_send, show textStart row1 = textStart row from by unfold textStart; rw [hr_send]]
                  exact hmatch0.sent_before (hr_state ▸ hft)
                written_eq := fun hft => by
                  rw [hent_eq, hr_send, show textStart row1 = textStart row from by unfold textStart; rw [hr_send],
                      written_snoc_nonSend _ (fun _ _ _ _ h => by dsimp only [ent] at h; cases h),
                      sentNew_snoc_dataUser _ _ hent_du]
                  exact hmatch0.written_eq (hr_state ▸ hft)
                send_buf_bytes := fun hft => by
                  rw [hent_eq, hr_send, show textStart row1 = textStart row from by unfold textStart; rw [hr_send],
                      sendStream_snoc_nonSend _ (fun _ _ _ _ h => by dsimp only [ent] at h; cases h)]
                  exact hmatch0.send_buf_bytes (hr_state ▸ hft)
                recv_buf_bytes := fun hft hne => by
                  have hft0 : HasFourTuple row.state := hr_state ▸ hft
                  have hne0 : row.state ≠ .SynSent := hr_state ▸ hne
                  obtain ⟨hrcvd, hnext_eq, hurg_prev, hbytes⟩ := hmatch0.recv_buf_bytes hft0 hne0
                  rw [hent_eq, hproto_eq, show last'.agreed = last.agreed from rfl,
                      receivedStream_snoc_receive, List.length_append, hd_len,
                      hr_rnext, hr_rfin, hr_rirs, hlen_rbuf'']
                  refine ⟨by omega, hnext_eq, fun hus hrf => ?_, fun k hk => ?_⟩
                  · have hus0 : row.recv_cold.urgent_signaled = true := by
                      cases h0 : row.recv_cold.urgent_signaled
                      · exact absurd (hurg0 h0) (by rw [hus]; simp)
                      · rfl
                    have hcons_eq := (hurg1 hus0).1
                    rw [hr_rnext, hr_rfin, hlen_rbuf'', hrf] at hcons_eq
                    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hcons_eq
                    rw [hrf] at hnext_eq
                    simp only [Bool.false_eq_true, ↓reduceIte, Nat.sub_zero] at hnext_eq
                    omega
                  · have hk0 : n.val + k < row.recv.buffer.len.val := by omega
                    have hpos0 : 0 < ((bufLaw laws).view row.recv.buffer.storage).length := by
                      have := hwf0.1.2.1; omega
                    have hpos1 : 0 < ((bufLaw laws).view row1.recv.buffer.storage).length := by
                      rw [hst_rbuf']; exact hpos0
                    have h1 := (ringByteAt_eq_of_ringBytes_getElem? (bufLaw laws) row1.recv.buffer hwf_rbuf'
                      (by rw [hlen_rbuf'']; exact hk)).2
                    have h2 := (ringByteAt_eq_of_ringBytes_getElem? (bufLaw laws) row.recv.buffer hwf0.1 hk0).2
                    have hrb_eq : ringByteAt (bufLaw laws) row1.recv.buffer k =
                        ringByteAt (bufLaw laws) row.recv.buffer (n.val + k) := by
                      rw [← h1, ← h2,
                          tcpOcts_getD _ _ (by rw [ringBytes, ringSlice_length _ _ _ hpos1, hlen_rbuf'']; exact hk),
                          tcpOcts_getD _ _ (by rw [ringBytes, ringSlice_length _ _ _ hpos0]; exact hk0),
                          List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                          hrb_drop', hmin_n, List.getElem?_drop]
                    rw [hrb_eq, Nat.add_assoc]
                    exact hbytes (n.val + k) hk0
                recv_early_bytes := fun hft hne r_run hr_mem p hp_lo hp_hi => by
                  have hft0 : HasFourTuple row.state := hr_state ▸ hft
                  have hne0 : row.state ≠ .SynSent := hr_state ▸ hne
                  rw [hr_rearly] at hr_mem
                  rw [hproto_eq, show last'.agreed = last.agreed from rfl, hr_rnext, hr_rirs]
                  have hne_early : 0 < row.recv.early.len.val := by
                    by_contra h0
                    have hz : row.recv.early.len = 0#usize := by
                      apply UScalar.eq_of_val_eq
                      change row.recv.early.len.val = 0; omega
                    rw [hz] at hr_mem
                    simp [TcpLayerSackInv.boardOf] at hr_mem
                  have hrun_wf := hwf0.2.2.2.2.2.2.2.1
                  have hr_bounds := hrun_wf.within r_run hr_mem
                  have hcap_pos : 0 < ((bufLaw laws).view row.recv.buffer.storage).length := by omega
                  have hstart_eq := hstart_early hne_early hcap_pos
                  rw [hmin_n] at hstart_eq
                  have hbyte_eq := ringByteAt_consume_early (bufLaw laws) row.recv.buffer row1.recv.buffer
                    n.val (p - row.recv.next.val) hcap_pos hn_le_buf hst_rbuf' hstart_eq hlen_rbuf''
                  dsimp only
                  rw [hbyte_eq]
                  exact hmatch0.recv_early_bytes hft0 hne0 r_run hr_mem p hp_lo hp_hi }
            obtain ⟨hallowed, hclock', hqueue', hreads', hrows', hnb', hdue', hot'⟩ :=
              live_dataUser_step_invs hrel.clock_inv hrel.host_queue hreads hrows hnb hdue
                now now1 nm row row1 init last ent hent_du hnow1_val rfl hslot hg hcl hsplit_c hmatch0
                h2_clk' h2_owed' h2_start' h2_len' h2_key' h2_turn' h2_rep' h2_dm' h2_da'
                h2_cnt' h2_other' hrow'_at
                hr_state hr_gen hr_ends hr_bound hr_timers hr_reset hr_reports (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) hr_now hdef'
                howes_mono hack_mono
                (fun hel => by
                  unfold IdleEligibleOrUserTimeoutActive at hel ⊢
                  rw [show row1.idle = row.idle from by rw [hrow'_eq],
                      show row1.keep_alive_at = row.keep_alive_at from by rw [hrow'_eq],
                      show row1.keep_alive_ms = row.keep_alive_ms from by rw [hrow'_eq],
                      show row1.keep_alive_owed = row.keep_alive_owed from by rw [hrow'_eq],
                      hr_state, hr_send,
                      show row1.user_timeout_at = row.user_timeout_at from by rw [hrow'_eq],
                      show row1.user_timeout_ms = row.user_timeout_ms from by rw [hrow'_eq],
                      show row1.probe_answered = row.probe_answered from by rw [hrow'_eq],
                      show row1.probes_unanswered = row.probes_unanswered from by rw [hrow'_eq]]
                  exact hel)
                (by rw [hr_send]) (by rw [hr_send]) (by rw [hr_send]) (by rw [hr_send])
                (by rw [hr_send]) hr_rto
                (by
                  obtain ⟨e1, e2, e3⟩ := hnb.idle_deadlines_exact nm.row row hslot
                  refine ⟨by rw [hr_timers, show row1.keep_alive_at = row.keep_alive_at from by rw [hrow'_eq],
                      show row1.user_timeout_at = row.user_timeout_at from by rw [hrow'_eq]]; exact e1,
                    fun hoff => by rw [show row1.keep_alive_at = row.keep_alive_at from by rw [hrow'_eq],
                      show row1.user_timeout_at = row.user_timeout_at from by rw [hrow'_eq],
                      show row1.keep_alive_owed = row.keep_alive_owed from by rw [hrow'_eq]]; exact e2 (by rw [← show row1.idle = row.idle from by rw [hrow'_eq]]; exact hoff),
                    fun hon => ?_⟩
                  obtain ⟨ek, eu⟩ := e3 (by rw [← show row1.idle = row.idle from by rw [hrow'_eq]]; exact hon)
                  refine ⟨?_, ?_⟩
                  · unfold keepAliveDeadline at ek ⊢
                    rw [show row1.keep_alive_at = row.keep_alive_at from by rw [hrow'_eq], hr_state,
                        show row1.keep_alive_owed = row.keep_alive_owed from by rw [hrow'_eq],
                        show row1.keep_alive_ms = row.keep_alive_ms from by rw [hrow'_eq], hr_send,
                        show row1.keep_alive_from = row.keep_alive_from from by rw [hrow'_eq],
                        show row1.probes_unanswered = row.probes_unanswered from by rw [hrow'_eq], hr_rto]; exact ek
                  · unfold userTimeoutDeadline at eu ⊢
                    rw [show row1.user_timeout_at = row.user_timeout_at from by rw [hrow'_eq], hr_state,
                        show row1.probe_answered = row.probe_answered from by rw [hrow'_eq],
                        show row1.user_timeout_ms = row.user_timeout_ms from by rw [hrow'_eq], hr_send,
                        show row1.outstanding_since = row.outstanding_since from by rw [hrow'_eq],
                        show row1.keep_alive_ms = row.keep_alive_ms from by rw [hrow'_eq],
                        show row1.probes_unanswered = row.probes_unanswered from by rw [hrow'_eq],
                        show row1.last_heard = row.last_heard from by rw [hrow'_eq],
                        show row1.keep_alive_from = row.keep_alive_from from by rw [hrow'_eq], hr_rto]; exact eu)
                (by rw [show row1.rtt_config = row.rtt_config from by rw [hrow'_eq]]; exact hnb.rtt_min_floor nm.row row hslot)
                (by rw [hr_send])
                (fun x => Or.inl (by rw [hr_send] at x; exact x))
                hcold'
                (by rw [hst_rbuf']; exact hrows.rx_shift_eq nm.row row hslot)
                (by
                  refine ⟨fun hcl' => absurd (hr_state ▸ hcl') hcl, fun hlis => ?_, fun hss => ?_⟩
                  · have hps := (hrows.pre_sync_clean nm.row row hslot).2.1 (hr_state ▸ hlis)
                    refine ⟨by rw [hr_send]; exact hps.1, by rw [hr_rfin]; exact hps.2.1,
                      UScalar.eq_of_val_eq (by rw [hlen_rbuf'', hps.2.2.1]; simp),
                      by rw [hr_redge, hr_rnext]; exact hps.2.2.2⟩
                  · have hps := (hrows.pre_sync_clean nm.row row hslot).2.2 (hr_state ▸ hss)
                    refine ⟨by rw [hr_rfin]; exact hps.1,
                      UScalar.eq_of_val_eq (by rw [hlen_rbuf'', hps.2.1]; simp),
                      by rw [hr_send]; exact hps.2.2.1,
                      by rw [hr_agreed]; exact hps.2.2.2⟩)
                (fun hft => by
                  rw [hr_send, show textStart row1 = textStart row from by unfold textStart; rw [hr_send]]
                  exact hrows.send_max_le_buf nm.row row hslot (hr_state ▸ hft))
                htr_ok hmatch' (by
                  refine ⟨hwf_rbuf', by rw [hr_send]; exact hwf0.2.1,
                    by rw [hst_rbuf']; exact hwf0.2.2.1,
                    by rw [hr_send]; exact hwf0.2.2.2.1,
                    by rw [hr_rearly]; exact hwf0.2.2.2.2.1,
                    by rw [show row1.sacked = row.sacked from by rw [hrow'_eq]]; exact hwf0.2.2.2.2.2.1,
                    by
                      unfold TcpLayerSackInv.SackBoardInv
                      rw [show row1.sacked = row.sacked from by rw [hrow'_eq], hr_send]
                      exact hwf0.2.2.2.2.2.2.1,
                    by
                      rw [hr_rearly, hr_rnext, hr_redge, hst_rbuf',
                          show row0.recv.buffer.storage = row.recv.buffer.storage from rfl, hlen_rbuf'']
                      exact TcpLayerTopDataArriveText.runsInv_mono_hi hwf0.2.2.2.2.2.2.2.1 (by omega),
                    by rw [show row1.ack_delay_ms = row.ack_delay_ms from by rw [hrow'_eq]]; exact hwf0.2.2.2.2.2.2.2.2.1,
                    by rw [show row1.challenge = row.challenge from by rw [hrow'_eq]]; exact hwf0.2.2.2.2.2.2.2.2.2.1,
                    by rw [show row1.keep_alive_ms = row.keep_alive_ms from by rw [hrow'_eq]]; exact hwf0.2.2.2.2.2.2.2.2.2.2.1,
                    by rw [show row1.user_timeout_ms = row.user_timeout_ms from by rw [hrow'_eq]]; exact hwf0.2.2.2.2.2.2.2.2.2.2.2.1,
                    by rw [show row1.idle = row.idle from by rw [hrow'_eq],
                           show row1.keep_alive_ms = row.keep_alive_ms from by rw [hrow'_eq],
                           show row1.user_timeout_ms = row.user_timeout_ms from by rw [hrow'_eq]]
                       exact hwf0.2.2.2.2.2.2.2.2.2.2.2.2.1,
                    fun hst => by rw [hr_state] at hst; exact absurd hst hcl,
                    fun hst => ⟨by rw [hr_timers]; exact (hwf0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (hr_state ▸ hst)).1,
                                by rw [hr_gen]; exact hgen_pos⟩,
                    fun hft => ?_⟩
                  have hfw := hwf0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (hr_state ▸ hft)
                  exact ⟨by rw [hr_send]; exact hfw.1,
                    by rw [hr_send]; exact hfw.2.1,
                    by rw [hr_send]; exact hfw.2.2.1,
                    by rw [hr_send]; exact hfw.2.2.2.1,
                    by rw [hr_send]; exact hfw.2.2.2.2.1,
                    by rw [hr_send]; exact hfw.2.2.2.2.2.1,
                    by rw [hr_send]; exact hfw.2.2.2.2.2.2.1,
                    by rw [hr_send]; exact hfw.2.2.2.2.2.2.2.1,
                    by rw [hr_agreed]; exact hfw.2.2.2.2.2.2.2.2.1,
                    by rw [hr_agreed]; exact hfw.2.2.2.2.2.2.2.2.2.1,
                    by rw [hr_rirs]; exact hfw.2.2.2.2.2.2.2.2.2.2.1,
                    by rw [hr_rirs, hr_rnext]; exact hfw.2.2.2.2.2.2.2.2.2.2.2.1,
                    by rw [hr_rnext, hr_redge]; exact hfw.2.2.2.2.2.2.2.2.2.2.2.2.1,
                    by rw [hr_redge, hr_rnext]; exact hfw.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                    by rw [hr_redge]; exact hfw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                    by rw [show row1.rtt_config = row.rtt_config from by rw [hrow'_eq]]; exact hfw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                    by rw [show row1.rtt = row.rtt from by rw [hrow'_eq]]; exact hfw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                    by rw [hr_rto]; exact hfw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                    by rw [hr_rto]; exact hfw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                    by rw [show row1.keep_alive_from = row.keep_alive_from from by rw [hrow'_eq], hr_now]
                       exact Nat.le_trans hfw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hnow_mono,
                    by rw [show row1.retrans = row.retrans from by rw [hrow'_eq], hr_now]
                       exact Nat.le_trans hfw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hnow_mono,
                    by rw [show row1.outstanding_since = row.outstanding_since from by rw [hrow'_eq], hr_now]
                       exact Nat.le_trans hfw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hnow_mono,
                    by rw [show row1.last_heard = row.last_heard from by rw [hrow'_eq], hr_now]
                       exact Nat.le_trans hfw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hnow_mono,
                    by unfold TxChecksumAndMtuOk
                       rw [hr_ends, show row1.tx_base_sum = row.tx_base_sum from by rw [hrow'_eq],
                           show row1.tx_max_len = row.tx_max_len from by rw [hrow'_eq]]
                       exact hfw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                    by rw [show row1.congestion = row.congestion from by rw [hrow'_eq],
                           show row1.cc = row.cc from by rw [hrow'_eq]]
                       exact hfw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                    by rw [hr_send, show textStart row1 = textStart row from by unfold textStart; rw [hr_send]]
                       exact hfw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                    by rw [hr_gen]; exact hgen_pos⟩)
            obtain ⟨hkept', hat'⟩ := kept_snoc_call_receive hrel.kept t nm data out out' n hallowed
            exact ⟨(.Received n, out'), s2, [ev], hcall_ok,
              ⟨hkept', hclock', hqueue', ⟨_, hreads', hrows', hnb', hdue'⟩⟩, hat', hot'⟩
    · -- Wrong generation -> `.Refused .ConnectionDoesNotExist`, row untouched!
      have ⟨hans, hout_eq, hrow'_same⟩ := hgen_ne hg
      subst hans; subst out'
      have hrows_all : ∀ i, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s2.rows i =
          mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows i := by
        intro i
        by_cases hi : i = nm.row
        · subst hi; rw [hrow'_same, hrow_s]
        · exact h2_other' i hi
      have ⟨hrel', hat', hot'⟩ := tcpTopRel_snoc_hostRefused hrel now now1 q
        .ConnectionDoesNotExist .connectionDoesNotExist out (tcpNameId nm) hnow1_val trivial
        ⟨_, hask_recv⟩ h2_clk' h2_owed' h2_start' h2_len' h2_key' h2_turn' h2_rep' h2_dm' h2_da'
        h2_cnt' (Or.inl hrows_all)
      exact ⟨(.Refused .ConnectionDoesNotExist, out), s2, _, hcall_ok, hrel', hat', hot'⟩

#print axioms call_receive

end TcpLayerTopDataRecv
