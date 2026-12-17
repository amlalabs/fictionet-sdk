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
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Data.Kept.OnTimeSnocHostRefused
import TcpLayer.Lemmas.Data.RelOnTime
import TcpLayer.Lemmas.Data.Ring.RingReadAtSpec
import TcpLayer.Lemmas.Data.Recv.ClosedReceive
import TcpLayer.Lemmas.Data.Recv.LiveReceive
import TcpLayer.Lemmas.Data.Recv.ReadableSpec
import TcpLayer.Lemmas.Data.Recv.ReceiveClosing
import TcpLayer.Lemmas.Data.Recv.ReceiveTaken
import TcpLayer.Lemmas.Data.User.Helpers.RetransRtoSnocDataUser
import TcpLayer.Lemmas.Data.User.Helpers.RowClock
import TcpLayer.Lemmas.Data.User.Helpers.TcpTopRelSnocHostRefusedWith
import TcpLayer.Lemmas.Data.User.TcpHostReceiveSpec
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Effect.Tcp.HostCall
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopDataRing TcpLayerTopDataUser
open TcpLayerTopDataRfc TcpLayerTopDataKept TcpLayerTopDataRelOnTime
open TcpLayerTopDataUserHelpers

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataRecv

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-! # Phase 2 `call_receive` (`Tcp.host_call` on `TcpHostCall.Receive`)

For every state `(s, l, h)` satisfying `TcpTopRel`, every `now`, name `nm`, `count` and `data`,
`tcpHostApi.call s now (.ReceiveRead nm count, data)` succeeds and preserves the relation:
* No row owns the name: logs `.hostRefused t ask .connectionDoesNotExist`.
* An open row with the peer's FIN taken and nothing unread: logs `.refused t (.receive [])
  .connectionClosing` on the record (`receive_closing`).
* An open row otherwise (`Received n`, `n = min count row.recv_buffer.len`): the caller read the
  ready octets in place (`Tcp::readable`); consumes `n` octets and logs them
  (`receive_taken`).
* A CLOSED row of the record: its unread octets, then its FIN or how it ended
  (`closed_receive`).

`ends` is the row's clause for that (`RowEnd`), and `numbered` that a row an OPEN numbered has its
name in the log. `ReceiveAnswered` gives the witness of the grown log, the row records over the
step, and that only a RECEIVE no record is named for is logged off it.
-/

variable {M Bf Rn Rw Ow : Type}

/-- Phase 2 `call_receive`: `Tcp.host_call` on `TcpHostCall.Receive nm`. -/
theorem call_receive_records
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (nm : fictionet_interface_streams.tcp.TcpName) (count : Usize)
    (data : Slice U8)
    (hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h) {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hrows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hnb : NotBeforeInv deviceMtu mem laws s cs l) (hdue : DueInv deviceMtu mem laws s cs l)
    (ends : ∀ row, SlotSome mem s nm.row row →
      RowEnd (bufLaw laws) row (cs (slotRecordId nm.row row)))
    (numbered : ∀ row, SlotSome mem s nm.row row → row.generation ≠ 0#u64 →
      slotRecordId nm.row row ∈ names (toHostLog l)) :
    ReceiveAnswered mem laws config key cookieKey deviceMtu s cs l h now nm (.ReceiveRead nm count, data) := by
  let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
  let t := r.clock l now
  let q : HostQ := (.ReceiveRead nm count, data)
  -- Step 1: `Tcp.step_clock`
  have hstep_clk := TcpLayerStepClock.step_clock_eq mem s now
  have hnow1_val := TcpLayerStepClock.effNow_val s now
  have hs1_eq := TcpLayerStepClock.stepped_eq s now
  unfold TcpLayerStepClock.effNow TcpLayerStepClock.stepped at hstep_clk hs1_eq
  unfold TcpLayerStepClock.effNow at hnow1_val
  set now1 : U64 := if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock
  set s1 : Tcp M Bf Rn Rw Ow := if TcpLayerStepClock.clockAt now > s.clock then { s with clock := TcpLayerStepClock.clockAt now } else s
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
  have hs1_adv : s1.advice_owed = s.advice_owed := by rw [hs1_eq]
  have hs1_dm : s1.deferred_mask = s.deferred_mask := by rw [hs1_eq]
  have hs1_da : s1.deferred_at = s.deferred_at := by rw [hs1_eq]
  have hs1_gen : s1.generation = s.generation := by rw [hs1_eq]
  -- Step 2: `Tcp.host_receive`
  have hcnt_ex : ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n :=
    let ⟨n, hc, _⟩ := hrows.count_ok; ⟨n, hc⟩
  have hwf_recv : ∀ row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows nm.row = ok (some row) →
      RingWf (bufLaw laws) row.recv_buffer ∧
      row.recv.edge.val - row.recv.next.val ≤ 1073741824 ∧
      (row.state = .Established ∨ row.state = .FinWait1 ∨ row.state = .FinWait2 →
        row.agreed.receive_shift.val ≤ 14 ∧ row.recv.next.val ≤ seq.LIMIT.val - 2) := by
    intro row hr
    rw [hs1_rows] at hr
    have hslot := slotSome_of_row_some laws hcnt_ex hr
    refine ⟨(hrows.slot_wf nm.row row hslot).recv_ring, ?_, ?_⟩
    · cases hst : row.state with
      | Closed => exact (hrows.pre_sync_clean nm.row row hslot).1 hst
      | Listen => exact (hrows.pre_sync_clean nm.row row hslot).2.1 hst |>.2.2.2
      | SynSent | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck | TimeWait =>
        have hft : HasFourTuple row.state := by simp [HasFourTuple, hst]
        exact ((hrows.slot_wf nm.row row hslot).connected hft).window_limit
    · intro synchronized
      have hft : HasFourTuple row.state := by
        rcases synchronized with state | state | state <;> simp [HasFourTuple, state]
      have shift := ((hrows.slot_wf nm.row row hslot).connected hft).receive_shift_le
      have next := ((hrows.slot_wf nm.row row hslot).connected hft).next_le_edge
      have edge := ((hrows.slot_wf nm.row row hslot).connected hft).edge_lt_limit
      exact ⟨shift, by omega⟩
  obtain ⟨ans, s2, hrecv, _, h2_clk, h2_gen, h2_owed, h2_start, h2_len, h2_key, h2_turn, h2_rep,
    h2_adv, h2_dm, h2_da, h2_ck, h2_am, h2_dev, h2_cnt, h2_other, h2_none, h2_some⟩ :=
    tcp_host_receive_spec mem laws s1 now1 nm count hwf_recv
  -- The caller reads the ready octets in place (`Tcp::readable`) before the call.
  obtain ⟨ra, rb, hread, hread_none, hread_some⟩ := tcp_readable_spec mem laws s nm
    (fun row hr => (hwf_recv row (by rw [hs1_rows]; exact hr)).1)
  obtain ⟨out', hout'⟩ : ∃ o : List U8, o = ra.val ++ rb.val := ⟨_, rfl⟩
  have hcall_ok : (tcpHostApi mem).call s now q = ok ((ans, out'), s2) := by
    simp only [tcpHostApi, TcpProtoSpec.HostCalls.inPlaceCall, q, hread, bind_ok]
    simp only [TcpEffect.Tcp.host_call_eq, hstep_clk, bind_ok]
    change (do let (ans, s') ← Tcp.host_receive mem s1 now1 nm count; ok ((ans, ra.val ++ rb.val), s')) = ok ((ans, out'), s2)
    rw [hrecv, hout']; simp only [bind_ok]; rfl
  have h2_clk' : s2.clock = now1 := h2_clk.trans hs1_clk
  have h2_owed' : s2.owed = s.owed := h2_owed.trans hs1_owed
  have h2_start' : s2.owed_start = s.owed_start := h2_start.trans hs1_start
  have h2_len' : s2.owed_len = s.owed_len := h2_len.trans hs1_len
  have h2_key' : s2.key = s.key := h2_key.trans hs1_key
  have h2_turn' : s2.turn = s.turn := h2_turn.trans hs1_turn
  have h2_rep' : s2.reports_owed = s.reports_owed := h2_rep.trans hs1_rep
  have h2_adv' : s2.advice_owed = s.advice_owed := h2_adv.trans hs1_adv
  have h2_dm' : s2.deferred_mask = s.deferred_mask := h2_dm.trans hs1_dm
  have h2_da' : s2.deferred_at = s.deferred_at := h2_da.trans hs1_da
  have h2_ck' : s2.cookies = s.cookies := h2_ck.trans (by rw [hs1_eq])
  have h2_am' : s2.cookie_ack_mtu = s.cookie_ack_mtu := h2_am.trans (by rw [hs1_eq])
  have h2_dev' : s2.device_mtu = s.device_mtu := h2_dev.trans (by rw [hs1_eq])
  have h2_gen' : s2.generation = s.generation := h2_gen.trans hs1_gen
  have h2_cnt' : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s2.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows := by
    rw [h2_cnt, hs1_rows]
  have h2_other' : ∀ i, i ≠ nm.row →
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s2.rows i =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i := by
    intro i hi; rw [h2_other i hi, hs1_rows]
  have hask_recv : tcpReading.above (ups h) (.call q) = .call (tcpNameId nm) .receive := rfl
  obtain ⟨o, _, hrow_s, _⟩ := laws.rows.1 s.rows nm.row
  cases o with
  | none =>
    have ⟨hans, hs2_eq⟩ := h2_none (by rw [hs1_rows]; exact hrow_s)
    have hout_eq : out' = [] := hout'.trans (hread_none hrow_s)
    subst hans; subst hout_eq
    have hrows_all : ∀ i, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s2.rows i =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i := by
      intro i; rw [hs2_eq, hs1_rows]
    have ⟨hrel', hat', hot', hR', hRows', hNB', hDue'⟩ := tcpTopRel_snoc_hostRefused_with hrel
      hreads hrows hnb hdue now now1 q
      .ConnectionDoesNotExist .connectionDoesNotExist [] (tcpNameId nm) hnow1_val trivial
      ⟨_, hask_recv⟩ (fun _ => rfl) h2_clk' h2_owed' h2_start' h2_len' h2_key' h2_turn' h2_rep' h2_adv' h2_dm' h2_da'
      h2_cnt' (Or.inl hrows_all)
    exact ⟨(.Refused .ConnectionDoesNotExist, []), s2, _, hcall_ok, hrel', hat', hot',
      ⟨cs, hR', hRows', hNB', hDue',
        fun hrec => TcpLayerTopRowsInvPlus.recordsInv_of_rows hrec h2_cnt' hrows_all⟩,
      fun _ listed _ => ⟨alone_of_mem listed, fun row found => by
        rw [hrow_s] at found; cases TcpLayerArrive.ok_inj found⟩⟩
  | some row =>
    have hslot : SlotSome mem s nm.row row := slotSome_of_row_some laws hcnt_ex hrow_s
    obtain ⟨hgen_ne, hgen_eq⟩ := h2_some row (by rw [hs1_rows]; exact hrow_s)
    by_cases owned : TcpEffect.ownsName row nm.generation
    · obtain ⟨hrefused, htaken⟩ := hgen_eq owned
      set now' : U64 := if now1 > row.now then now1 else row.now
      have hrec_id : slotRecordId nm.row row = tcpNameId nm := by
        unfold slotRecordId tcpNameId; rw [owned.1]
      have hnow_le1 : row.now.val ≤ now1.val := by
        have before := hrel.clock_inv.row_now_le nm.row row hslot
        rw [hnow1_val]
        exact Nat.le_trans before (Nat.le_max_right _ _)
      obtain ⟨hnow_mono, hnow_le⟩ : row.now.val ≤ now'.val ∧ now'.val ≤ now1.val :=
        row_clock_bounds hnow_le1
      have hout_row : out' = ringBytes (bufLaw laws) row.recv_buffer :=
        hout'.trans ((hread_some row hrow_s).1 owned)
      by_cases hcl : row.state = .Closed
      · by_cases named : tcpNameId nm ∈ names (toHostLog l)
        · rw [hout_row] at hcall_ok
          exact (closed_receive hrel hreads hrows hnb hdue hnow1_val hslot owned hcl named
            (hrec_id ▸ ends row hslot)
            { clock := h2_clk', owed := h2_owed', start := h2_start', len := h2_len', key := h2_key'
              turn := h2_turn', reports := h2_rep', advice := h2_adv', mask := h2_dm'
              deferred := h2_da', count := h2_cnt', other := h2_other', generation := h2_gen'
              cookies := h2_ck', cookieMtu := h2_am', deviceMtu := h2_dev' }
            hnow_mono hnow_le hrefused htaken).answered hcall_ok
        have zero : row.generation = 0#u64 :=
          Classical.byContradiction fun some_ => named (hrec_id ▸ numbered row hslot some_)
        obtain ⟨len, noFin, none_⟩ := (ends row hslot).fresh hcl zero
        have refusal : TcpEffect.receiveRefusal row = some .ConnectionDoesNotExist := by
          unfold TcpEffect.receiveRefusal TcpEffect.receiveEnd
          rw [len, noFin, none_, show row.incarnation.state = .Closed from hcl]
          rfl
        obtain ⟨⟨te, converted, hans⟩, hrow'_at⟩ := hrefused _ refusal
        rw [TcpEffect.tcp_error_of_eq] at converted
        obtain rfl := Library.ok_inj converted
        have hout_eq : out' = [] := by
          rw [hout_row]
          show ringSlice _ _ row.recv_buffer.len.val = []
          rw [len]
          exact ringSlice_zero _ _
        subst hans; subst hout_eq
        have hrows_cl : ∃ i0 row_cl, SlotSome mem s i0 row_cl ∧ row_cl.state = .Closed ∧
            (∀ i, i ≠ i0 → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s2.rows i =
              mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i) ∧
            mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s2.rows i0 =
              ok (some { row_cl with now := if now1 > row_cl.now then now1 else row_cl.now }) :=
          ⟨nm.row, row, hslot, hcl, h2_other', hrow'_at⟩
        have ⟨hrel', hat', hot', hR', hRows', hNB', hDue'⟩ := tcpTopRel_snoc_hostRefused_with hrel
          hreads hrows hnb hdue now now1 q
          .ConnectionDoesNotExist .connectionDoesNotExist [] (tcpNameId nm) hnow1_val trivial
          ⟨_, hask_recv⟩ (fun _ => rfl) h2_clk' h2_owed' h2_start' h2_len' h2_key' h2_turn' h2_rep' h2_adv' h2_dm' h2_da'
          h2_cnt' (Or.inr hrows_cl)
        exact ⟨(.Refused .ConnectionDoesNotExist, []), s2, _, hcall_ok, hrel', hat', hot',
          ⟨cs, hR', hRows', hNB', hDue',
            fun hrec => TcpLayerTopRowsInvPlus.recordsInv_gone hrec h2_cnt' h2_other' hslot hrow'_at
              (by show ¬ HasFourTuple row.state; rw [hcl]; exact id) (fun _ _ => rfl)⟩,
          fun _ listed _ => ⟨alone_of_mem listed, fun _ _ _ => named⟩⟩
      · -- Live non-Closed row (`row.state ≠ .Closed`)!
        have hwf0 := hrows.slot_wf nm.row row hslot
        have hinc_ex : ∃ inc, (cs (tcpNameId nm)).getLast? = some inc ∧
            RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (tcpNameId nm) row inc ∧
            row.generation.val > 0 := by
          cases hst : row.state with
          | Closed => exact absurd hst hcl
          | Listen =>
            obtain ⟨_, inc, hgl, hm, hgpos⟩ := hwf0.listener hst
            exact ⟨inc, by rw [← hrec_id]; exact hgl, by rw [← hrec_id]; exact hm, hgpos⟩
          | SynSent | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck | TimeWait =>
            have hft : HasFourTuple row.state := by simp [HasFourTuple, hst]
            obtain ⟨inc, hgl, hm, hgpos⟩ := (hrows.connected hslot hft).matched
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
            EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes deviceMtu) key net 0 tcpEndpointConfig
              last.agreed (entries (last.carried ++ last.own)) last.start.isReopened
                (hostStaleOffer (toHostLog l) cs (tcpNameId nm) last)
                (hostHandedOff (toHostLog l) cs (tcpNameId nm) last) (last.own.any Ev.isRebuilt) := by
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
        have C : LiveReceive mem laws config key cookieKey deviceMtu s l h now nm cs now1 now' s2 row init last :=
          ⟨hrel, hreads, hrows, hnb, hdue, hnow1_val, hslot, owned, hcl, hsplit_c, hmatch0, hgen_pos,
            hlast_tr, hlast_time, hnow_mono, hnow_le, h2_clk', h2_owed', h2_start', h2_len', h2_key', h2_turn', h2_rep',
            h2_adv', h2_dm', h2_da', h2_cnt', h2_other', h2_gen', h2_ck', h2_am', h2_dev'⟩
        by_cases hclosing : row.recv_buffer.len.val = 0 ∧
            (row.recv.fin = true ∨ row.state = .Closing ∨ row.state = .LastAck ∨ row.state = .TimeWait)
        · have empty : ¬ row.recv_buffer.len > 0#usize := by
            intro some_
            have positive : 0 < row.recv_buffer.len.val := some_
            omega
          have refusal : TcpEffect.receiveRefusal row = some .ConnectionClosing := by
            unfold TcpEffect.receiveRefusal TcpEffect.receiveEnd
            rw [ite_eq_right empty]
            rcases hclosing.2 with fin | state | state | state
            · rw [ite_eq_left fin]
            all_goals
              change row.incarnation.state = _ at state
              rw [state]
              split <;> rfl
          obtain ⟨⟨te, converted, hans⟩, hrow'_at⟩ := hrefused _ refusal
          rw [TcpEffect.tcp_error_of_eq] at converted
          obtain rfl := Library.ok_inj converted
          have hout_eq : out' = [] := by
            rw [hout_row]
            show ringSlice _ _ row.recv_buffer.len.val = []
            rw [hclosing.1, ringSlice_zero]
          have hrf : row.recv.fin = true := by
            rcases hclosing.2 with hfin | hst | hst | hst
            · exact hfin
            all_goals
              have hft : HasFourTuple row.state := by simp [HasFourTuple, hst]
              have hnot_ss : row.state ≠ .SynSent := by
                intro bad
                rw [hst] at bad
                cases bad
              obtain ⟨_, _, _, _, _, hpf, _⟩ := hmatch0.rcv_sync hft hnot_ss
              have hpeer : (peerFinSeq last.agreed last.proto).isSome = true := by
                have hsync := hmatch0.state_sync hft
                rw [hst] at hsync
                simp only [timeWait, closing, lastAck, Bool.and_eq_true] at hsync
                first
                | exact hsync.2.1.1.2
                | exact hsync.2.2.1.2
                | exact hsync.1.2
              rw [hpeer] at hpf
              exact hpf.symm
          exact (receive_closing C hrf hclosing.1 hans hout_eq hrow'_at).answered hcall_ok
        · have good : 0 < row.recv_buffer.len.val ∨ (row.recv.fin = false ∧
              row.state ≠ .Closing ∧ row.state ≠ .LastAck ∧ row.state ≠ .TimeWait) := by
            by_cases unread : 0 < row.recv_buffer.len.val
            · exact .inl unread
            · have zero : row.recv_buffer.len.val = 0 := by omega
              exact .inr ⟨Bool.eq_false_iff.mpr fun h => hclosing ⟨zero, .inl h⟩,
                fun h => hclosing ⟨zero, .inr (.inl h)⟩,
                fun h => hclosing ⟨zero, .inr (.inr (.inl h))⟩,
                fun h => hclosing ⟨zero, .inr (.inr (.inr h))⟩⟩
          have refusal : TcpEffect.receiveRefusal row = none := by
            unfold TcpEffect.receiveRefusal TcpEffect.receiveEnd
            rcases good with unread | ⟨noFin, notClosing, notLast, notWait⟩
            · exact ite_eq_left unread
            · rw [noFin]
              change row.incarnation.state ≠ _ at notClosing notLast notWait hcl
              split
              · rfl
              · cases state : row.incarnation.state <;>
                  first | rfl | exact absurd state hcl | exact absurd state notClosing |
                    exact absurd state notLast | exact absurd state notWait
          have window := (hwf_recv row (by rw [hs1_rows]; exact hrow_s)).2
          exact (receive_taken C good (htaken refusal) hout_row window.1 window.2).answered hcall_ok
    · -- Stale name -> `.Refused .ConnectionDoesNotExist`, row untouched!
      have ⟨hans, hrow'_same⟩ := hgen_ne owned
      have hout_eq : out' = [] := hout'.trans ((hread_some row hrow_s).2 owned)
      subst hans; subst hout_eq
      have hrows_all : ∀ i, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s2.rows i =
          mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i := by
        intro i
        by_cases hi : i = nm.row
        · subst hi; rw [hrow'_same, hrow_s]
        · exact h2_other' i hi
      have ⟨hrel', hat', hot', hR', hRows', hNB', hDue'⟩ := tcpTopRel_snoc_hostRefused_with hrel
        hreads hrows hnb hdue now now1 q
        .ConnectionDoesNotExist .connectionDoesNotExist [] (tcpNameId nm) hnow1_val trivial
        ⟨_, hask_recv⟩ (fun _ => rfl) h2_clk' h2_owed' h2_start' h2_len' h2_key' h2_turn' h2_rep' h2_adv' h2_dm' h2_da'
        h2_cnt' (Or.inl hrows_all)
      exact ⟨(.Refused .ConnectionDoesNotExist, []), s2, _, hcall_ok, hrel', hat', hot',
        ⟨cs, hR', hRows', hNB', hDue',
          fun hrec => TcpLayerTopRowsInvPlus.recordsInv_of_rows hrec h2_cnt' hrows_all⟩,
        fun _ listed _ => ⟨alone_of_mem listed, fun other found own => by
          rw [hrow_s] at found
          exact (owned (Option.some.inj (TcpLayerArrive.ok_inj found) ▸ own)).elim⟩⟩

#print axioms call_receive_records
end TcpLayerTopDataRecv
