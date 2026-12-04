import TcpProtoSpec.SendStream
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowCongestionHistory
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Data.Kept.OnTimeSnocHostRefused
import TcpLayer.Lemmas.Data.RelOnTime
import TcpLayer.Lemmas.Data.Rfc.EndpointTraceUntimedSnocDataUser
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Data.Ring.RingReadAtSpec
import TcpLayer.Lemmas.Data.Send.SendDataIwKept
import TcpLayer.Lemmas.Data.User.Helpers.DataUserPreservesSync
import TcpLayer.Lemmas.Data.User.Helpers.LiveDataUserStepInvs
import TcpLayer.Lemmas.Data.User.Helpers.RetransRtoSnocDataUser
import TcpLayer.Lemmas.Data.User.Helpers.TcpTopRelSnocHostRefusedWith
import TcpLayer.Lemmas.Data.User.Kept
import TcpLayer.Lemmas.Data.User.TcpHostReceiveSpec
import TcpLayer.Lemmas.Data.User.UserSendDataSpec
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.Reads.RowMatchesIncRowFrame
import TcpLayer.Lemmas.Frame.RowBoundsOfRowsInv
import TcpLayer.Lemmas.Frame.Trans
import TcpLayer.Lemmas.Row.Iw.Count
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Reads.SynUnseenOfSame
import TcpLayer.Lemmas.RowsInvPlus.Kit
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.RowsInvPlus.Steps
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopDataRing TcpLayerTopDataUser
open TcpLayerTopDataRfc TcpLayerTopDataKept TcpLayerTopDataRelOnTime
open TcpLayerTopDataUserHelpers

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataSend

variable {M Bf Rn Rw Ow : Type}

/-- Phase 2 `call_send`: `Tcp.host_call` on `TcpHostCall.Send nm urgent`. -/
theorem call_send_records
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (nm : fictionet_interface_streams.tcp.TcpName)
    (urgent : Bool) (data out : Slice U8)
    (hrel : TcpTopRel mem laws config key s l h) {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hrows : RowsInv mem laws config key s cs l)
    (hnb : NotBeforeInv mem laws s cs l) (hdue : DueInv mem laws s cs l) :
    TcpLayerTopRowsInvPlus.CallOblRecords mem laws config key s cs l h now
      (.Send nm urgent, data, out) := by
  let r := tcpHostForm config.receive_bytes key
  let t := r.clock l now
  let q : HostQ := (.Send nm urgent, data, out)
  have hicmp := hrel.kept.allowed.2.2.2.2.1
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
  -- Step 2: `Tcp.host_send`
  have hcnt_ex : ∃ n, mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows = ok n :=
    let ⟨n, hc, _⟩ := hrows.count_ok; ⟨n, hc⟩
  have hwf_send : ∀ row, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s1.rows nm.row = ok (some row) →
      RingWf (bufLaw laws) row.send_buffer := by
    intro row hr
    rw [hs1_rows] at hr
    exact (hrows.slot_wf nm.row row (slotSome_of_row_some laws hcnt_ex hr)).send_ring
  obtain ⟨ans, s2, hsend, h2_clk, h2_owed, h2_start, h2_len, h2_key, h2_turn, h2_rep, h2_adv,
    h2_dm, h2_da, h2_cnt, h2_other, h2_none, h2_some⟩ :=
    tcp_host_send_spec mem laws s1 now1 nm data urgent hwf_send
  have hcall_ok : (tcpHostApi mem).call s now q = ok ((ans, out), s2) := by
    simp only [tcpHostApi, Tcp.host_call, q, hstep_clk, bind_ok]
    change (do let (ans, s', out') ← (do let (tha, self2) ← Tcp.host_send mem s1 now1 nm data urgent; ok (tha, self2, out)); ok ((ans, out'), s')) = ok ((ans, out), s2)
    rw [hsend]; simp only [bind_ok]
    change (do let (ans, s', out') ← ok (ans, s2, out); ok ((ans, out'), s')) = ok ((ans, out), s2)
    simp only [bind_ok]; rfl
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
  have h2_cnt' : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s2.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows := by
    rw [h2_cnt, hs1_rows]
  have h2_other' : ∀ i, i ≠ nm.row →
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s2.rows i =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows i := by
    intro i hi; rw [h2_other i hi, hs1_rows]
  have hask_send : tcpReading.above (ups h) (.call q) =
      .call (tcpNameId nm) (.send (tcpOcts data.val) urgent false) := rfl
  -- Case split on slot `nm.row` in `s.rows`
  obtain ⟨o, _, hrow_s, _⟩ := laws.rows.1 s.rows nm.row
  cases o with
  | none =>
    have ⟨hans, hs2_eq⟩ := h2_none (by rw [hs1_rows]; exact hrow_s)
    subst hans
    have hrows_all : ∀ i, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s2.rows i =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows i := by
      intro i; rw [hs2_eq, hs1_rows]
    have ⟨hrel', hat', hot', hR', hRows', hNB', hDue'⟩ := tcpTopRel_snoc_hostRefused_with hrel
      hreads hrows hnb hdue now now1 q
      .ConnectionDoesNotExist .connectionDoesNotExist out (tcpNameId nm) hnow1_val trivial
      ⟨_, hask_send⟩ h2_clk' h2_owed' h2_start' h2_len' h2_key' h2_turn' h2_rep' h2_adv' h2_dm' h2_da'
      h2_cnt' (Or.inl hrows_all)
    exact ⟨(.Refused .ConnectionDoesNotExist, out), s2, _, hcall_ok, hrel', hat', hot',
      cs, hR', hRows', hNB', hDue',
      fun hrec => TcpLayerTopRowsInvPlus.recordsInv_of_rows hrec h2_cnt' hrows_all⟩
  | some row =>
    have hslot : SlotSome mem s nm.row row := slotSome_of_row_some laws hcnt_ex hrow_s
    obtain ⟨hgen_ne, hgen_eq⟩ := h2_some row (by rw [hs1_rows]; exact hrow_s)
    by_cases hg : row.generation = nm.generation
    · -- Matching generation!
      obtain ⟨res, row', hsd, hrow'_at, hres_ok, hres_err⟩ := hgen_eq hg
      set now' : U64 := if now1 > row.now then now1 else row.now
      set row0 : conn.Conn Bf Rn := { row with now := now' }
      have hwf0 := hrows.slot_wf nm.row row hslot
      obtain ⟨res0, row0', hsd0, hwf_sbuf', hscap', hdef', hlim', herr_spec, hok_spec⟩ :=
        user_send_data_spec
          mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst
          (bufLaw laws) row0 data urgent hwf0.send_ring
      rw [hsd0] at hsd
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hsd)
      by_cases hcl : row.state = .Closed
      · -- Closed row -> `send_refusal` returns `some .ConnectionDoesNotExist` (or `.ConnectionClosing`? Wait: check!)
        -- Wait: on `Closed` row, can `row.send.fin ≠ .None`? Let's check `user_send_refusal_spec`!
        -- Wait: `RowsInv` does NOT say `Closed → send.fin = .None`!
        -- Let's handle BOTH `e = .ConnectionDoesNotExist` AND `e = .ConnectionClosing`?
        -- WAIT: on `Closed` row, `user.Conn.send_refusal` checks `send.fin == Fin::None` FIRST!
        -- Wait: in `TcpLayerTopDataSend`, if `row.state = .Closed` and `row.send.fin ≠ .None`, `send_refusal` returns `.ConnectionClosing`!
        -- And `tcp_error_of .ConnectionClosing = ok .ConnectionClosing` -> `tcpErrorMatches .ConnectionClosing .connectionClosing`!
        -- And `.hostRefused t ask .connectionClosing` is ALSO valid for `Closed` row (actually `hostRefused` takes ANY `why : CallError`)!
        -- Wait: let's check `kept_snoc_hostRefused` — `hostRefused` allows ANY `why` with `tcpErrorMatches te why`!
        obtain ⟨oref, href, href_none, href_dne, href_rsu, href_cl⟩ := user_send_refusal_spec row0
        have hres_is_err : ∃ e, res0 = .Err e := by
          cases res0 with
          | Ok u =>
            exfalso
            have hnone := (hok_spec rfl).1
            rw [href] at hnone
            have hor := (href_none.mp (TcpLayerArrive.ok_inj hnone)).2
            show False
            have : row0.incarnation.state = .Closed := hcl
            rcases hor with h | h | h | h <;> rw [this] at h <;> cases h
          | Err e => exact ⟨e, rfl⟩
        obtain ⟨e, rfl⟩ := hres_is_err
        obtain ⟨hrow'_eq, _⟩ := herr_spec e rfl
        obtain ⟨te, hte_eq, hans_eq⟩ := hres_err e rfl
        subst hans_eq
        have hwhy : ∃ why : CallError, tcpErrorMatches te why := by
          cases e <;> simp [tcp_error_of] at hte_eq <;> subst hte_eq <;>
            first | exact ⟨.connectionDoesNotExist, trivial⟩
                  | exact ⟨.connectionClosing, trivial⟩
                  | exact ⟨.connectionAlreadyExists, trivial⟩
                  | exact ⟨.remoteSocketUnspecified, trivial⟩
                  | exact ⟨.invalidRemote, trivial⟩
                  | exact ⟨.insufficientResources, trivial⟩
                  | exact False.elim (by
                      -- `PortInUse` is never returned by `send_data`
                      rcases (herr_spec .PortInUse rfl).2 with h1 | ⟨_, h2, _⟩
                      · rw [href] at h1
                        have hsome := TcpLayerArrive.ok_inj h1
                        by_cases hf : row0.send.fin = .None
                        · have : oref = some .ConnectionDoesNotExist := href_dne.mpr ⟨hf, hcl⟩
                          rw [this] at hsome; cases hsome
                        · have : oref = some .ConnectionClosing := href_cl.mpr (Or.inl hf)
                          rw [this] at hsome; cases hsome
                      · cases h2)
        obtain ⟨why, hwhy_m⟩ := hwhy
        have hrows_cl : ∃ i0 row_cl, SlotSome mem s i0 row_cl ∧ row_cl.state = .Closed ∧
            (∀ i, i ≠ i0 → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s2.rows i =
              mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows i) ∧
            mem.fictionet_corelayerRowsSelf_RowsConnInst.row s2.rows i0 =
              ok (some { row_cl with now := if now1 > row_cl.now then now1 else row_cl.now }) :=
          ⟨nm.row, row, hslot, hcl, h2_other', by
            show mem.fictionet_corelayerRowsSelf_RowsConnInst.row s2.rows nm.row = ok (some row0)
            rw [← hrow'_eq]; exact hrow'_at⟩
        have ⟨hrel', hat', hot', hR', hRows', hNB', hDue'⟩ := tcpTopRel_snoc_hostRefused_with hrel
          hreads hrows hnb hdue now now1 q
          te why out (tcpNameId nm) hnow1_val hwhy_m ⟨_, hask_send⟩
          h2_clk' h2_owed' h2_start' h2_len' h2_key' h2_turn' h2_rep' h2_adv' h2_dm' h2_da'
          h2_cnt' (Or.inr hrows_cl)
        exact ⟨(.Refused te, out), s2, _, hcall_ok, hrel', hat', hot',
          cs, hR', hRows', hNB', hDue',
          fun hrec => TcpLayerTopRowsInvPlus.recordsInv_gone (row' := row0) hrec h2_cnt' h2_other' hslot
            (by rw [← hrow'_eq]; exact hrow'_at) (by show ¬ HasFourTuple row.state; rw [hcl]; exact id)
            (fun _ _ => rfl)⟩
      · -- Live non-Closed row (`row.state ≠ .Closed`)!
        have hrec_id : slotRecordId nm.row row = tcpNameId nm := by
          unfold slotRecordId tcpNameId; rw [hg]
        have hinc_ex : ∃ inc, (cs (tcpNameId nm)).getLast? = some inc ∧
            RowMatchesInc (bufLaw laws) (runsLaw laws) l (tcpNameId nm) row inc ∧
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
            EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net 0 tcpEndpointConfig
              last.agreed (entries (last.carried ++ last.own)) last.start.isReopened := by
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
        obtain ⟨oref, href, href_none, href_dne, href_rsu, href_cl⟩ := user_send_refusal_spec row0
        have hnow_mono : row.now.val ≤ row0.now.val := by
          show row.now.val ≤ now'.val
          by_cases hgt : now1 > row.now
          · have : row.now.val < now1.val := hgt; simp [now', hgt]; omega
          · simp [now', hgt]
        cases res0 with
        | Err e =>
          obtain ⟨hrow'_eq, herr_disj⟩ := herr_spec e rfl
          obtain ⟨te, hte_eq, hans_eq⟩ := hres_err e rfl
          subst hans_eq
          have hnot_dne : e ≠ .ConnectionDoesNotExist := by
            intro heq; subst heq
            rcases herr_disj with h1 | ⟨_, h2, _⟩
            · rw [href] at h1
              have hcl0 := (href_dne.mp (TcpLayerArrive.ok_inj h1)).2
              exact hcl hcl0
            · cases h2
          have hvalid_e : e = .RemoteSocketUnspecified ∨ e = .ConnectionClosing ∨ e = .InsufficientResources := by
            rcases herr_disj with h1 | ⟨_, h2, _⟩
            · rw [href] at h1
              have ho_eq : oref = some e := TcpLayerArrive.ok_inj h1
              cases e with
              | RemoteSocketUnspecified => exact Or.inl rfl
              | ConnectionClosing => exact Or.inr (Or.inl rfl)
              | InsufficientResources => exact Or.inr (Or.inr rfl)
              | ConnectionDoesNotExist => exact absurd rfl hnot_dne
              | ConnectionAlreadyExists | InvalidRemote | PortInUse =>
                exfalso
                by_cases hf : row0.send.fin = .None
                · cases hst : row0.state with
                  | Closed => exact hcl hst
                  | Listen =>
                    have := href_rsu.mpr ⟨hf, hst⟩; rw [ho_eq] at this; cases this
                  | SynSent | SynReceived | Established | CloseWait =>
                    have := href_none.mpr ⟨hf, by simp [hst]⟩; rw [ho_eq] at this; cases this
                  | FinWait1 | FinWait2 | Closing | LastAck | TimeWait =>
                    have := href_cl.mpr (Or.inr (by simp [hst])); rw [ho_eq] at this; cases this
                · have := href_cl.mpr (Or.inl hf); rw [ho_eq] at this; cases this
            · exact Or.inr (Or.inr h2)
          obtain ⟨why, hwhy_m, hwhy_rsu, hwhy_cl, hwhy_ir⟩ := map_send_call_error e te hte_eq hnot_dne hvalid_e
          let ent : Entry Msg := .refused t (.send (tcpOcts data.val) urgent false) why
          have hent_du : IsDataUserEntry ent := Or.inr (Or.inr (Or.inl ⟨t, tcpOcts data.val, urgent, false, why, rfl⟩))
          let ev : CallsEv Msg := .host (.conn (tcpNameId nm) ⟨none, none, .entry ent⟩)
          let last' : Inc Msg := { last with own := last.own ++ [.entry ent] }
          have hmeta := dataUser_preserves_meta tcpEndpointConfig last.agreed (last.carried ++ last.own)
            last.start.isReopened hent_du
          have htr_ok : ∀ net, network last.pair = some net →
              EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net 0 tcpEndpointConfig
                last.agreed (entries (last.carried ++ last.own) ++ [ent]) last.start.isReopened := by
            intro net hnet
            refine endpointTraceUntimed_snoc_dataUser hent_du (hlast_tr net hnet)
              hmatch0.no_pending_obl hlast_time trivial trivial trivial ?_
            dsimp only [ent]
            rcases hvalid_e with rfl | rfl | rfl
            · have hwhy_eq := hwhy_rsu rfl; subst hwhy_eq
              rcases herr_disj with h1 | ⟨_, h2, _⟩
              · rw [href] at h1
                have hlis : row.state = .Listen := (href_rsu.mp (TcpLayerArrive.ok_inj h1)).2
                exact (hmatch0.listen_sync hlis).2.1
              · cases h2
            · have hwhy_eq := hwhy_cl rfl; subst hwhy_eq
              rcases herr_disj with h1 | ⟨_, h2, _⟩
              · rw [href] at h1
                have hcl_cond := href_cl.mp (TcpLayerArrive.ok_inj h1)
                have hnot_lis : row.state ≠ .Listen := by
                  intro hlis
                  have hps := (hrows.pre_sync_clean nm.row row hslot).2.1 hlis
                  rcases hcl_cond with hfin | hst <;> (try exact hfin hps.1)
                  have hlis' : row0.incarnation.state = .Listen := hlis
                  rcases hst with h | h | h | h | h <;> rw [hlis'] at h <;> cases h
                have hft : HasFourTuple row.state := by
                  cases hst : row.state <;> first | exact absurd hst hcl | exact absurd hst hnot_lis | exact trivial
                have hfin_ne : row.send.fin ≠ .None := by
                  rcases hcl_cond with hfin | hst
                  · exact hfin
                  · exact hmatch0.fin_in_closing hst
                exact ⟨(hmatch0.live_sync hft).1, (hmatch0.fin_called_iff hft).mp hfin_ne⟩
              · cases h2
            · have hwhy_eq := hwhy_ir rfl; subst hwhy_eq
              rcases herr_disj with h1 | ⟨h1, _, _⟩
              · rw [href] at h1
                exfalso
                have ho_eq : oref = some .InsufficientResources := TcpLayerArrive.ok_inj h1
                by_cases hf : row0.send.fin = .None
                · cases hst : row0.state with
                  | Closed => exact hcl hst
                  | Listen => have := href_rsu.mpr ⟨hf, hst⟩; rw [ho_eq] at this; cases this
                  | SynSent | SynReceived | Established | CloseWait =>
                    have := href_none.mpr ⟨hf, by simp [hst]⟩; rw [ho_eq] at this; cases this
                  | FinWait1 | FinWait2 | Closing | LastAck | TimeWait =>
                    have := href_cl.mpr (Or.inr (by simp [hst])); rw [ho_eq] at this; cases this
                · have := href_cl.mpr (Or.inl hf); rw [ho_eq] at this; cases this
              · rw [href] at h1
                obtain ⟨hfin0, hst0⟩ := href_none.mp (TcpLayerArrive.ok_inj h1)
                have hft : HasFourTuple row.state := by
                  change HasFourTuple row0.incarnation.state
                  rcases hst0 with h | h | h | h <;> simp [HasFourTuple, h]
                have hnot_cl : (entries last.log).any Entry.closeCall ≠ true := by
                  intro hc
                  exact (hmatch0.fin_called_iff hft).mpr hc hfin0
                have hnot_lis : listening (entries last.log) = false := by
                  rw [hmatch0.listening_eq]
                  rcases hst0 with h | h | h | h <;> rw [show row.state = _ from h]
                exact ⟨(hmatch0.live_sync hft).1, hnot_cl, hnot_lis⟩
          have hmatch' : RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ [ev]) (tcpNameId nm) row0' last' := by
            rw [hrow'_eq]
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
                rfl
                rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
                rfl rfl rfl rfl rfl rfl rfl rfl rfl
            have hrr := retrans_rto_snoc_dataUser tcpEndpointConfig.rto last.agreed (entries last.log) hent_du
            refine TcpLayerTopFrame.rowMatchesInc_frame_extendLast hmatch0
              (TcpLayerTopFrame.rowBounds_of_rowsInv hrows hslot) []
              (fun p _ => by
                cases p <;> first
                  | exact hnow_mono
                  | repeat' constructor)
              TcpLayerTopDataUserKept.dataUserKept
              (TcpLayerTopDataUserKept.dataUser_log_kept (tcpNameId nm) l last hent_du
                (noPending_snoc_dataUser hent_du hmatch0.no_pending_obl)) ?_
            frame_rest
            case listen_sync =>
              change TcpLayerTopFrame.Fld.holds _ _ _ _ row0 last' .listen_sync
              exact fun hst => by
                obtain ⟨a1, a2, a3, a4, a5, a6⟩ := (TcpLayerTopFrame.rowMatchesInc_field hmatch0 .listen_sync) hst
                refine ⟨by rw [hlog_eq]; exact hmeta.2.2.2.2.2.2.2.1.trans a1,
                  by rw [hlog_eq]; exact hmeta.2.2.2.2.2.2.1.trans a2,
                  by rw [hproto_eq]; exact a3, ?_, ?_, ?_⟩
                · rw [hto_snoc, awaitsAt_snoc_nonOpen (tcpNameId nm) (tcpNameId nm) (toHostLog l) _ rfl]
                  exact a4
                · intro e0 he0
                  rw [hent_eq, List.mem_append, List.mem_singleton] at he0
                  rcases he0 with he0 | rfl
                  · exact a5 e0 he0
                  · trivial
                · intro x hx
                  let lev : Tagged Msg := ⟨none, none, .entry ent⟩
                  have hsub_eq : subLog (tcpNameId nm) (toHostLog (l ++ [ev])) =
                      subLog (tcpNameId nm) (toHostLog l) ++ [lev] := by
                    rw [hto_snoc, subLog_append]; simp [subLog, lev]
                  have hlen_own : last'.own.length = last.own.length + 1 := by simp [last']
                  rw [hsub_eq, hlen_own] at hx
                  have hsub_len : (subLog (tcpNameId nm) (toHostLog l) ++ [lev]).length =
                      (subLog (tcpNameId nm) (toHostLog l)).length + 1 := by simp
                  rw [hsub_len] at hx
                  have hdiff_eq : (subLog (tcpNameId nm) (toHostLog l)).length + 1 - (last.own.length + 1) =
                      (subLog (tcpNameId nm) (toHostLog l)).length - last.own.length := by omega
                  rw [hdiff_eq] at hx
                  have hdrop_app : (subLog (tcpNameId nm) (toHostLog l) ++ [lev]).drop
                      ((subLog (tcpNameId nm) (toHostLog l)).length - last.own.length) =
                      (subLog (tcpNameId nm) (toHostLog l)).drop
                        ((subLog (tcpNameId nm) (toHostLog l)).length - last.own.length) ++
                      [lev] := by
                    rw [List.drop_append_of_le_length (Nat.sub_le _ _)]
                  rw [hdrop_app, List.mem_append, List.mem_singleton] at hx
                  rcases hx with hx | rfl
                  · exact a6 x hx
                  · rfl
            case syn_recv_listen_carried =>
              change TcpLayerTopFrame.Fld.holds _ _ _ _ row0 last' .syn_recv_listen_carried
              exact fun hsr hop hftw => by
                have hph_snoc : phase last.agreed (proj (entries (last.log ++ [.entry ent]))) ≠ .start := by
                  rw [entries_snoc_entry, proj_snoc_dataUser _ hent_du]
                  show phase last.agreed last.proto ≠ .start
                  rw [hmatch0.phase_eq]; unfold rowPhase; rw [hsr]; dsimp only; decide
                have hlc : listenCarried last.agreed last'.log = listenCarried last.agreed last.log := by
                  rw [hlog_eq]
                  exact listenCarried_snoc_nonSetting hph_snoc (fun _ _ h => by dsimp only [ent] at h; cases h)
                rw [show last'.agreed = last.agreed from rfl, hlc, hto_snoc,
                  awaitsAt_snoc_nonOpen (tcpNameId nm) (tcpNameId nm) (toHostLog l)
                    ⟨none, none, .entry ent⟩ rfl]
                exact hmatch0.syn_recv_listen_carried hsr hop hftw
            case rx_urgent_sync =>
              change TcpLayerTopFrame.Fld.holds _ _ _ _ row0 last' .rx_urgent_sync
              exact fun hft hne hnf => by
                rw [hproto_eq, hent_eq, receivedStream_snoc_nonReceive _ (fun _ _ h => by dsimp only [ent] at h; cases h)]
                exact hmatch0.rx_urgent_sync hft hne hnf
            case cong_sync =>
              change TcpLayerTopFrame.Fld.holds _ _ _ _ row0 last' .cong_sync
              exact hsync_cong
            case ecn_sync =>
              change TcpLayerTopFrame.Fld.holds _ _ _ _ row0 last' .ecn_sync
              exact hsync_ecn
            case urgent_sync =>
              change TcpLayerTopFrame.Fld.holds _ _ _ _ row0 last' .urgent_sync
              exact fun hft => by
                rw [hent_eq, hproto_eq, urgentEndOffset_snoc_refused]; exact hmatch0.urgent_sync hft
            case karn_sync =>
              change TcpLayerTopFrame.Fld.holds _ _ _ _ row0 last' .karn_sync
              exact hsync_karn
            case written_eq =>
              change TcpLayerTopFrame.Fld.holds _ _ _ _ row0 last' .written_eq
              exact fun hft => by
                rw [hent_eq, written_snoc_nonSend _ (fun _ _ _ _ h => by dsimp only [ent] at h; cases h),
                    sentNew_snoc_dataUser _ _ hent_du]
                exact hmatch0.written_eq hft
            case send_buf_bytes =>
              change TcpLayerTopFrame.Fld.holds _ _ _ _ row0 last' .send_buf_bytes
              exact fun hft => by
                rw [hent_eq, sendStream_snoc_nonSend _ (fun _ _ _ _ h => by dsimp only [ent] at h; cases h)]
                exact (TcpLayerTopFrame.rowMatchesInc_field hmatch0 .send_buf_bytes) hft
            case recv_buf_bytes =>
              change TcpLayerTopFrame.Fld.holds _ _ _ _ row0 last' .recv_buf_bytes
              exact fun hft hne => by
                rw [hent_eq, hproto_eq, receivedStream_snoc_nonReceive _ (fun _ _ h => by dsimp only [ent] at h; cases h)]
                exact hmatch0.recv_buf_bytes hft hne
            case rx_urgent_floor =>
              change TcpLayerTopFrame.Fld.holds _ _ _ _ row0 last' .rx_urgent_floor
              exact fun hft hne hnf => by
                rw [hproto_eq, hent_eq, receivedStream_snoc_nonReceive _ (fun _ _ h => by dsimp only [ent] at h; cases h)]
                exact hmatch0.rx_urgent_floor hft hne hnf
          obtain ⟨hallowed, hclock', hqueue', hreads', hrows', hnb', hdue', hot'⟩ :=
            live_dataUser_step_invs (hr_isn := by rw [hrow'_eq]) (hr_chosen := by rw [hrow'_eq])
              (hr_ka_owed := by rw [hrow'_eq]) (hr_ka_from := by rw [hrow'_eq]) (hr_lka := by rw [hrow'_eq])
              hrel.clock_inv hrel.host_queue hicmp hreads hrows hnb hdue
              now now1 nm row row0' init last ent hent_du hnow1_val rfl hslot hg hcl hsplit_c hmatch0
              h2_clk' h2_owed' h2_start' h2_len' h2_key' h2_turn' h2_rep' h2_adv' h2_dm' h2_da'
              h2_cnt' h2_other' hrow'_at (by rw [hrow'_eq])
              (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq])
              (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq])
              (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq])
              (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq])
              (fun x => by rw [hrow'_eq]; exact x) (fun x => by rw [hrow'_eq]; exact x)
              (fun x => by rw [hrow'_eq]; exact x)
              (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq])
              (by rw [hrow'_eq]) (by rw [hrow'_eq])
              (by
                rw [hrow'_eq]
                obtain ⟨d1, d2, d3, d4, -⟩ := hnb.idle_deadlines_exact nm.row row hslot
                exact ⟨d1, d2, d3, d4⟩)
              (by rw [hrow'_eq]; exact hnb.rtt_min_floor nm.row row hslot)
              (by rw [hrow'_eq])
              (fun x => Or.inl (by rw [hrow'_eq] at x; exact x))
              (by rw [hrow'_eq]; exact hrows.cold_mask_sound nm.row row hslot)
              (by rw [hrow'_eq]; exact hrows.rx_shift_eq nm.row row hslot)
              (by rw [hrow'_eq])
              (by rw [hrow'_eq]; exact hrows.pre_sync_clean nm.row row hslot)
              (by rw [hrow'_eq]; exact hrows.est_recv_fin nm.row row hslot)
              (by rw [hrow'_eq]; exact hrows.send_max_le_buf nm.row row hslot)
              htr_ok hmatch' (by
                rw [hrow'_eq]
                refine { hwf0 with
                    listener := fun hst => ⟨(hwf0.listener hst).1, hgen_pos⟩
                    connected := fun hft => ?_ }
                have hfw := hwf0.connected hft
                have clocks := (hrows.connected hslot hft)
                exact { hfw with
                    keep_alive_from := Nat.le_trans clocks.keep_alive_from hnow_mono
                    una_since := Nat.le_trans clocks.una_since hnow_mono
                    outstanding_since := Nat.le_trans clocks.outstanding_since hnow_mono
                    last_heard := Nat.le_trans clocks.last_heard hnow_mono
                    tx_checksum_mtu := ((hrows.connected hslot hft).tx_checksum_mtu :)
                    congestion_wf := ((hrows.connected hslot hft).congestion_wf :)
                    fin_sent := ((hrows.connected hslot hft).fin_sent :)
                    window_storage := ((hrows.connected hslot hft).window_storage :)
                    probe_since := ((hrows.connected hslot hft).probe_since).imp id (fun h => Nat.le_trans h hnow_mono)
                    matched := hgen_pos })
          obtain ⟨hkept', hat'⟩ := kept_snoc_call_refused hrel.kept t q (tcpNameId nm)
            (.send (tcpOcts data.val) urgent false) te why out hwhy_m hask_send hallowed
          have hlogE : entries last'.log = entries last.log ++ [ent] := by
            have hlog_eq : last'.log = last.log ++ [.entry ent] := by
              unfold Conn.log; simp [last', List.append_assoc]
            rw [hlog_eq, entries_snoc_entry]
          have hproto' : last'.proto = last.proto := by
            change proj (entries last'.log) = proj (entries last.log)
            rw [hlogE]
            exact TcpLayerTopDataUserHelpers.proj_snoc_dataUser _ hent_du
          have hrecs : TcpLayerTopRowsInvPlus.RecordsInv laws s cs →
              TcpLayerTopRowsInvPlus.RecordsInv laws s2
                (fun n => if n = tcpNameId nm then init ++ [last'] else cs n) := by
            intro hrec
            refine TcpLayerTopRowsInvPlus.recordsInv_step hrec h2_cnt' h2_other'
              (fun n hn => ite_eq_right (by rw [← hrec_id]; exact hn)) hslot hrow'_at ?_
            intro old
            have hid' : slotRecordId nm.row row0' = tcpNameId nm := by
              rw [TcpLayerTopRowsInvPlusSteps.recordId_of_generation (show row0'.generation = row.generation by rw [hrow'_eq])]; exact hrec_id
            rw [hrec_id, hsplit_c] at old
            have key : ∀ L, L = init ++ [last'] → TcpLayerTopRowsInvPlus.LastRecords (runsLaw laws) row0' L := by
              intro L hL
              subst hL
              exact old.of_snoc (TcpLayerTopRowsInvPlus.ReopenKept.of_same (by rw [hrow'_eq]) (by rw [hrow'_eq])
                (by rw [hrow'_eq]; exact hnow_mono))
                (fun rr => TcpLayerTopRowsInvPlusSteps.rowRecords_of_snoc_dataUser (rxtEq := by rw [hrow'_eq]) (opened := by rw [hrow'_eq]) (persist := by rw [hrow'_eq]) (resendEq := by rw [hrow'_eq]) (creditEq := by rw [hrow'_eq]) (limitedEq := fun h => by rw [hrow'_eq]; exact h) (budgetEq := by rw [hrow'_eq]) (sentEq := by rw [hrow'_eq]) (partialEq := by rw [hrow'_eq]) (cursor := fun o => TcpLayerTopRowReads.timeoutResendCursor_of_same o (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq])) rr hent_du (by rw [hrow'_eq]) (by rw [hrow'_eq])
                  (by rw [hrow'_eq]) (by rw [hrow'_eq]) (TcpLayerTopRowsInvPlusSteps.SendColdKept.of_eq (by rw [hrow'_eq])) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq])
                  (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]; exact hnow_mono) (by rw [hrow'_eq])
                  (fun oldF => TcpLayerTopRowReads.synSent_of_same oldF (fun h0 => by rw [hrow'_eq]; exact h0) (fun h0 => by rw [hrow'_eq]; exact h0) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq])
                    (fun o => by rw [hproto']; exact o) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]; exact hnow_mono) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq])
                    (fun b => by rw [hproto']; exact b) (by rw [hrow'_eq]) (by rw [hrow'_eq])
                    (fun o => by rw [hproto']; exact TcpLayerTopRowReads.ourSynIss_of_send o (by rw [hrow'_eq]))
                    (by rw [hrow'_eq]) (by rw [hrow'_eq])
                    (fun h => by rw [hrow'_eq]; exact h) (fun h => by rw [hrow'_eq]; exact h)
                    (fun h => by rw [hrow'_eq]; exact h)
                    (fun _ h => by rw [hrow'_eq]; exact h))
                  (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) rfl hlogE
                  (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq])
                  (by rw [hrow'_eq]) (by rw [hrow'_eq]) (fun h => by rw [hrow'_eq]; exact h)
                  (by rw [hrow'_eq]) (by rw [hrow'_eq]; rfl) (by rw [hrow'_eq]) (by rw [hrow'_eq])
                  (fun old => TcpLayerTopRowReads.closingNoText_of_same old (by rw [hrow'_eq])
                    (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]))
                  (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]))
            exact key _ (ite_eq_left hid')
          exact ⟨(.Refused te, out), s2, [ev], hcall_ok,
            ⟨hkept', hclock', hqueue', ⟨_, hreads', hrows', hnb', hdue'⟩,
              hrel.no_wire_close.appendCalls (NoWireClose.conn (by intro _ equal; simp [ent] at equal)), hrel.no_rtt_cleared.appendCalls (NoRttClearLog.conn (by intro _ equal; simp [ent] at equal)),
              hrel.open_first.appendCalls (NoActiveOpen.conn (by intro _ _ _ _ equal; simp [ent] at equal))⟩, hat', hot',
            _, hreads', hrows', hnb', hdue', hrecs⟩
        | Ok u =>
          cases u
          have hans_eq : ans = .Taken := hres_ok rfl
          subst hans_eq
          obtain ⟨href_ok, hroom_ok, hlim_ok, hrow'_eq, hstart', hlen', hrb', hurg_f, hurg_t⟩ := hok_spec rfl
          rw [href] at href_ok
          obtain ⟨hfin_none, hst_ok⟩ := href_none.mp (TcpLayerArrive.ok_inj href_ok)
          have hft : HasFourTuple row.state := by
            rcases hst_ok with h | h | h | h <;> rw [show row.state = _ from h] <;> simp [HasFourTuple]
          have hnot_cl : (entries last.log).any Entry.closeCall = false := by
            cases hc : (entries last.log).any Entry.closeCall
            · rfl
            · exact absurd hfin_none ((hmatch0.fin_called_iff hft).mpr hc)
          have hnot_lis : listening (entries last.log) = false := by
            rw [hmatch0.listening_eq]
            rcases hst_ok with h | h | h | h <;> rw [show row.state = _ from h]
          let ent : Entry Msg := .user t (.send (tcpOcts data.val) urgent false)
          have hent_du : IsDataUserEntry ent := Or.inl ⟨t, tcpOcts data.val, urgent, false, rfl⟩
          let ev : CallsEv Msg := .host (.conn (tcpNameId nm) ⟨none, none, .entry ent⟩)
          let last' : Inc Msg := { last with own := last.own ++ [.entry ent] }
          have hmeta := dataUser_preserves_meta tcpEndpointConfig last.agreed (last.carried ++ last.own)
            last.start.isReopened hent_du
          have htr_ok : ∀ net, network last.pair = some net →
              EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net 0 tcpEndpointConfig
                last.agreed (entries (last.carried ++ last.own) ++ [ent]) last.start.isReopened := by
            intro net hnet
            exact endpointTraceUntimed_snoc_dataUser hent_du (hlast_tr net hnet)
              hmatch0.no_pending_obl hlast_time
              ⟨(hmatch0.live_sync hft).1, by show (entries last.log).any Entry.closeCall ≠ true; rw [hnot_cl]; simp, hnot_lis⟩
              hnot_cl trivial trivial
          -- Field projections from `hrow'_eq`
          have hr_state : row0'.state = row.state := by rw [hrow'_eq]
          have hr_gen : row0'.generation = row.generation := by rw [hrow'_eq]
          have hr_ends : row0'.ends = row.ends := by rw [hrow'_eq]
          have hr_bound : row0'.bound = row.bound := by rw [hrow'_eq]
          have hr_timers : row0'.timers = row.timers := by rw [hrow'_eq]
          have hr_reset : row0'.reset = row.reset := by rw [hrow'_eq]
          have hr_reports : row0'.reports = row.reports := by rw [hrow'_eq]
          have hr_now : row0'.now = now' := by rw [hrow'_eq]
          have hr_owes : row0'.owes = true := by rw [hrow'_eq]
          have hr_ack : row0'.ack_owed = row.ack_owed := by rw [hrow'_eq]
          have hr_iss : row0'.send.iss = row.send.iss := by rw [hrow'_eq]
          have hr_una : row0'.send.una = row.send.una := by rw [hrow'_eq]
          have hr_next : row0'.send.next = row.send.next := by rw [hrow'_eq]
          have hr_max : row0'.send.max = row.send.max := by rw [hrow'_eq]
          have hr_fin : row0'.send.fin = row.send.fin := by rw [hrow'_eq]
          have hr_recv : row0'.recv = row.recv := by rw [hrow'_eq]
          have hr_rbuf : row0'.recv_buffer = row.recv_buffer := by rw [hrow'_eq]
          have hr_early : row0'.early = row.early := by rw [hrow'_eq]
          have hr_rcold : row0'.recv_cold = row.recv_cold := by rw [hrow'_eq]
          have hr_agreed : row0'.agreed = row.agreed := by rw [hrow'_eq]
          have hr_rto : row0'.rtt.rto = row.rtt.rto := by rw [hrow'_eq]
          have hr_ts : textStart row0' = textStart row := by unfold textStart; rw [hr_una, hr_iss]
          have hmax_le_buf0 : row.send.max.val ≤ textStart row + row.send_buffer.len.val := by
            have hmb := hrows.send_max_le_buf nm.row row hslot hft
            rw [hfin_none] at hmb; simpa using hmb
          have hfw := hwf0.connected hft
          have clocks := (hrows.connected hslot hft)
          have receiveBounds := (hrows.connected hslot hft)
          have rttBounds := (hrows.connected hslot hft)
          have hcold' : ColdMaskSound row0' :=
            user_send_data_cold_sound _ _ (bufLaw laws) row0 row0' data urgent (.Ok ())
              hwf0.send_ring hsd0 (hrows.cold_mask_sound nm.row row hslot)
          -- Prove `RowMatchesInc` for `(row0', last')`
          have hmatch' : RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ [ev]) (tcpNameId nm) row0' last' := by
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
                hr_una hr_max (by rw [hrow'_eq]) (by rw [hrow'_eq])
                (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) hr_reports
                (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq])
                (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq])
                (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq])
            have hrr := retrans_rto_snoc_dataUser tcpEndpointConfig.rto last.agreed (entries last.log) hent_du
            refine TcpLayerTopFrame.rowMatchesInc_frame_extendLast hmatch0
              (TcpLayerTopFrame.rowBounds_of_rowsInv hrows hslot) [.sendBuffer, .sendColdUrgent]
              (fun p hp => by
                cases p <;> first
                  | exact absurd (by decide) hp
                  | (rw [hrow'_eq]; exact hnow_mono)
                  | (rw [hrow'_eq]; simp [TcpLayerTopFrame.Part.Same, row0, TcpLayerUser.connSynTimestampOffer]))
              TcpLayerTopDataUserKept.dataUserKept
              (TcpLayerTopDataUserKept.dataUser_log_kept (tcpNameId nm) l last hent_du
                (noPending_snoc_dataUser hent_du hmatch0.no_pending_obl)) ?_
            frame_rest
            case listen_sync =>
              change TcpLayerTopFrame.Fld.holds _ _ _ _ row0' last' .listen_sync
              exact fun hst => by rw [hr_state] at hst; exact False.elim (by rcases hst_ok with h | h | h | h <;> rw [show row.state = _ from h] at hst <;> cases hst)
            case syn_recv_listen_carried =>
              change TcpLayerTopFrame.Fld.holds _ _ _ _ row0' last' .syn_recv_listen_carried
              exact fun hsr hop hftw => by
                have hsr0 : row.state = .SynReceived := hr_state ▸ hsr
                have hph_snoc : phase last.agreed (proj (entries (last.log ++ [.entry ent]))) ≠ .start := by
                  rw [entries_snoc_entry, proj_snoc_dataUser _ hent_du]
                  show phase last.agreed last.proto ≠ .start
                  rw [hmatch0.phase_eq]; unfold rowPhase; rw [hsr0]; dsimp only; decide
                have hlc : listenCarried last.agreed last'.log = listenCarried last.agreed last.log := by
                  rw [hlog_eq]
                  exact listenCarried_snoc_nonSetting hph_snoc (fun _ _ h => by dsimp only [ent] at h; cases h; rfl)
                rw [show last'.agreed = last.agreed from rfl, hlc, hr_bound, hr_ends, hto_snoc,
                  awaitsAt_snoc_nonOpen (tcpNameId nm) (tcpNameId nm) (toHostLog l)
                    ⟨none, none, .entry ent⟩ rfl]
                exact hmatch0.syn_recv_listen_carried hsr0
                  (by rw [← show row0'.opened = row.opened from by rw [hrow'_eq]]; exact hop)
                  (by rw [← show row0'.reopen = row.reopen from by rw [hrow'_eq]]; exact hftw)
            case rx_urgent_sync =>
              change TcpLayerTopFrame.Fld.holds _ _ _ _ row0' last' .rx_urgent_sync
              exact fun _ hne hnf => by
                rw [hproto_eq, hent_eq, hr_recv, hr_rcold,
                    receivedStream_snoc_nonReceive _ (fun _ _ h => by dsimp only [ent] at h; cases h)]
                exact hmatch0.rx_urgent_sync hft (hr_state ▸ hne) (hr_recv ▸ hnf)
            case cong_sync =>
              change TcpLayerTopFrame.Fld.holds _ _ _ _ row0' last' .cong_sync
              exact hsync_cong
            case ecn_sync =>
              change TcpLayerTopFrame.Fld.holds _ _ _ _ row0' last' .ecn_sync
              exact hsync_ecn
            case syn_unacked_no_text =>
              change TcpLayerTopFrame.Fld.holds _ _ _ _ row0' last' .syn_unacked_no_text
              exact fun _ _ hfw => by
                have hfw0 : row0.incarnation.state = .FinWait1 := by
                  change row.state = .FinWait1
                  rwa [hr_state] at hfw
                rcases hst_ok with h | h | h | h <;> rw [h] at hfw0 <;> cases hfw0
            case urgent_sync =>
              change TcpLayerTopFrame.Fld.holds _ _ _ _ row0' last' .urgent_sync
              exact fun _ => by
                rw [hent_eq, hproto_eq, urgentEndOffset_snoc_send, hr_iss]
                cases urgent with
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  obtain ⟨hsc_eq, -⟩ := hurg_f rfl
                  rw [show row0'.send_cold = row.send_cold from hsc_eq]
                  exact hmatch0.urgent_sync hft
                | true =>
                  simp only [↓reduceIte]
                  obtain ⟨hua, hurg_val⟩ := hurg_t rfl
                  have hsb := (hmatch0.send_buf_bytes hft).1
                  rw [hfin_none] at hsb; simp only [Nat.sub_zero] at hsb
                  have hwr_eq : written (entries last.log) = (sendStream (entries last.log)).length := rfl
                  have hlen_eq : row0'.send_buffer.len.val = row.send_buffer.len.val + data.val.length := hlen'
                  have hok_tr := (hreads.1 (tcpNameId nm) hmatch0.in_names).2.2.2.2.2.2.2.2 last (by rw [hsplit_c]; simp)
                  obtain ⟨net0, _, _, htr0⟩ := hok_tr
                  have hack_eq := ackedStreamOffset_eq_of_noFin (bufLaw laws) (runsLaw laws)
                    (config := config) (key := key) htr0 hmatch0 hft (Or.inl hfin_none)
                    hfw.iss_le_una (Nat.le_trans hfw.una_le_next hfw.next_le_max) (span_of_room hfw.send_room) hmax_le_buf0
                  have hu64_max : U64.max = 2 ^ 64 - 1 := by simp [U64.max_def, U64.numBits]
                  have hmax_us : UScalar.max .U64 = 2 ^ 64 - 1 := by simp [UScalar.max, U64.max_def, U64.numBits]
                  have hlim_val : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; rfl
                  have hmax_lt : row.send.max.val < seq.LIMIT.val := hfw.max_lt_limit
                  have hbuf_le : row0'.send_buffer.len.val ≤ Usize.max / 2 :=
                    Nat.le_trans hwf_sbuf'.2.1 hwf_sbuf'.1
                  have husize_le : Usize.max ≤ U64.max := usize_max_le_u64_max
                  have hts_sat : (if row0.send.una >= core.num.U64.saturating_add row0.send.iss 1#u64
                      then row0.send.una else core.num.U64.saturating_add row0.send.iss 1#u64).val =
                      textStart row := by
                    have hs1 : (core.num.U64.saturating_add row0.send.iss 1#u64).val = row.send.iss.val + 1 := by
                      rw [core.num.U64.saturating_add_val_eq]
                      have h1v : (1#u64).val = 1 := rfl
                      have hiss0 : row0.send.iss = row.send.iss := rfl
                      have := hfw.iss_le_una; have := hfw.una_le_next; have := hfw.next_le_max
                      rw [hmax_us, hiss0]; omega
                    unfold textStart
                    by_cases hge : row0.send.una >= core.num.U64.saturating_add row0.send.iss 1#u64
                    · have hgev : (core.num.U64.saturating_add row0.send.iss 1#u64).val ≤ row.send.una.val := hge
                      simp only [hge, ↓reduceIte]; show row.send.una.val = _; omega
                    · have hltv : row.send.una.val < (core.num.U64.saturating_add row0.send.iss 1#u64).val := by
                        have : ¬ (core.num.U64.saturating_add row0.send.iss 1#u64).val ≤ row.send.una.val := hge; omega
                      simp only [hge, ↓reduceIte, hs1]; omega
                  have hcast_len : (UScalar.cast .U64 row0'.send_buffer.len).val = row0'.send_buffer.len.val := by
                    rw [UScalar.cast_val_eq]; simp only [UScalarTy.numBits]
                    exact Nat.mod_eq_of_lt (by omega)
                  have hurg_eq : row0'.send_cold.urgent.val = textStart row + row0'.send_buffer.len.val := by
                    rw [hurg_val, core.num.U64.saturating_add_val_eq, hts_sat, hcast_len]
                    have hts_le : textStart row ≤ row.send.max.val + 1 := by
                      unfold textStart; have := hfw.iss_le_una; have := hfw.una_le_next; have := hfw.next_le_max; omega
                    rw [hmax_us]; omega
                  have hts_ge : row.send.iss.val + 1 ≤ textStart row := by unfold textStart; omega
                  refine ⟨fun _ => by rw [hurg_eq, hwr_eq, hsb, tcpOcts_length]; omega, ?_⟩
                  rw [hua, decide_eq_true_eq, hack_eq, hwr_eq, hsb, tcpOcts_length]
                  omega
            case karn_sync =>
              change TcpLayerTopFrame.Fld.holds _ _ _ _ row0' last' .karn_sync
              exact hsync_karn
            case sent_before =>
              change TcpLayerTopFrame.Fld.holds _ _ _ _ row0' last' .sent_before
              exact fun _ y hy_lo hy_hi => by
                rw [hproto_eq, hr_max]
                rw [hr_ts] at hy_lo hy_hi; rw [hr_una] at hy_hi
                by_cases hold : y < textStart row + row.send_buffer.len.val
                · exact hmatch0.sent_before hft y hy_lo (by omega)
                · have hge_max : row.send.max.val ≤ y := by omega
                  have hdec_f : decide (y < row.send.max.val) = false := by
                    rw [decide_eq_false_iff_not]; omega
                  rw [hdec_f]
                  have hok := (hreads.1 (tcpNameId nm) hmatch0.in_names).2.2.2.2.2.2.2.2 last (by rw [hsplit_c]; simp)
                  obtain ⟨net0, _, _, htr0⟩ := hok
                  have hv0 := htr0.2.2.2.2.1
                  have hiss_or : (sndState last.agreed last.proto).iss = none ∨
                      ((sndState last.agreed last.proto).una = UInt32.ofNat row.send.una.val ∧
                       (sndState last.agreed last.proto).nxt = UInt32.ofNat row.send.max.val ∧
                       row.send.una.val ≤ row.send.max.val ∧
                       row.send.max.val - row.send.una.val ≤ 1073741826) := by
                    by_cases hlt_im : row.send.iss.val < row.send.max.val
                    · right
                      have hss := hmatch0.snd_sync hft hlt_im
                      exact ⟨hss.2.1, hss.2.2.1, by have := hfw.una_le_next; have := hfw.next_le_max; omega, (span_of_room hfw.send_room)⟩
                    · left
                      have heq_im : row.send.max.val = row.send.iss.val := by
                        have := hfw.iss_le_una; have := hfw.una_le_next; have := hfw.next_le_max; omega
                      have hos_nil := (hmatch0.unsent_syn_no_syns hft heq_im).1
                      have hiss_none : ∀ p0, ourSyns p0 = [] → (sndState last.agreed p0).iss = none := by
                        intro p0
                        induction p0 using List.reverseRecOn with
                        | nil => intro _; rfl
                        | append_singleton pre ev0 ih =>
                          intro hos
                          have hos_pre : ourSyns pre = [] := by
                            unfold ourSyns txs at hos ⊢
                            rw [List.filterMap_append, List.map_append, List.filter_append] at hos
                            exact (List.append_eq_nil_iff.mp hos).1
                          have hpre_none := ih hos_pre
                          rw [sndState_snoc]; unfold sndStep
                          cases ev0 with
                          | sent tx0 =>
                            have hns : tx0.seg.isSyn = false := by
                              by_contra hs
                              have hs' : tx0.seg.isSyn = true := Bool.eq_true_of_not_eq_false hs
                              have hm : tx0.seg ∈ ourSyns (pre ++ [.sent tx0]) := by
                                unfold ourSyns txs; rw [List.filterMap_append, List.map_append, List.filter_append]
                                exact List.mem_append_right _ (by simp [Event.tx?, hs'])
                              rw [hos] at hm; cases hm
                            dsimp only; split_ifs with h1 h2 <;>
                              first | exact hpre_none | exact absurd h2 (by rw [hns]; decide) | (rw [hpre_none]; exact hpre_none)
                          | received _ => dsimp only; simp [hpre_none]
                          | _ => exact hpre_none
                      exact hiss_none last.proto hos_nil
                  exact sentBefore_false_of_ge_max hv0 hiss_or hge_max (by omega)
            case written_eq =>
              change TcpLayerTopFrame.Fld.holds _ _ _ _ row0' last' .written_eq
              exact fun _ => by
                have hlen_eq : row0'.send_buffer.len.val = row.send_buffer.len.val + data.val.length := hlen'
                rw [hent_eq, written_snoc_send, sentNew_snoc_dataUser _ _ hent_du,
                    show last'.agreed = last.agreed from rfl,
                    tcpOcts_length, hr_ts, hr_max, hlen_eq, hmatch0.written_eq hft]
                omega
            case send_buf_bytes =>
              change TcpLayerTopFrame.Fld.holds _ _ _ _ row0' last' .send_buf_bytes
              exact fun _ => by
                have hlen_eq : row0'.send_buffer.len.val = row.send_buffer.len.val + data.val.length := hlen'
                rw [hent_eq, sendStream_snoc_send, hr_ts, hr_iss, hr_una, hr_fin]
                obtain ⟨hs_len, hs_at⟩ := (TcpLayerTopFrame.rowMatchesInc_field hmatch0 .send_buf_bytes) hft
                refine ⟨by rw [List.length_append, tcpOcts_length, hs_len, hlen_eq]; omega, fun k hk => ?_⟩
                rw [hlen_eq] at hk
                have hpos' : 0 < ((bufLaw laws).view row0'.send_buffer.storage).length := by have := hwf_sbuf'.2.1; omega
                have hrb'_len : (ringBytes (bufLaw laws) row0'.send_buffer).length = row0'.send_buffer.len.val :=
                  ringSlice_length _ _ _ hpos'
                by_cases hk0 : k < row.send_buffer.len.val
                · have hpos0 : 0 < ((bufLaw laws).view row.send_buffer.storage).length := by have := hwf0.send_ring.2.1; omega
                  have hrb0_len : (ringBytes (bufLaw laws) row.send_buffer).length = row.send_buffer.len.val :=
                    ringSlice_length _ _ _ hpos0
                  rw [List.getElem?_append_left (by rw [hs_len]; omega), hs_at k hk0]
                  congr 1
                  have h1 := ringByteAt_eq_of_ringBytes_getElem? (bufLaw laws) row0'.send_buffer hwf_sbuf' (by rw [hlen_eq]; omega)
                  have h2 := ringByteAt_eq_of_ringBytes_getElem? (bufLaw laws) row.send_buffer hwf0.send_ring hk0
                  have hget : (ringBytes (bufLaw laws) row0'.send_buffer)[k]? = (ringBytes (bufLaw laws) row.send_buffer)[k]? := by
                    rw [hrb', List.getElem?_append_left (by rw [hrb0_len]; exact hk0)]
                  rw [← h1.2, ← h2.2,
                      tcpOcts_getD _ _ (by rw [hrb0_len]; exact hk0),
                      tcpOcts_getD _ _ (by rw [hrb'_len, hlen_eq]; omega),
                      List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, hget]
                · have hge0 : row.send_buffer.len.val ≤ k := by omega
                  have hdk : k - row.send_buffer.len.val < data.val.length := by omega
                  have hrb0_len : (ringBytes (bufLaw laws) row.send_buffer).length = row.send_buffer.len.val := by
                    by_cases hcap0 : ((bufLaw laws).view row.send_buffer.storage).length = 0
                    · have := hwf0.send_ring.2.2.2 hcap0; rw [this.2]; simp [ringBytes, ringSlice, hcap0]
                    · exact ringSlice_length _ _ _ (Nat.pos_of_ne_zero hcap0)
                  rw [hfin_none] at hs_len ⊢
                  simp only [Nat.sub_zero] at hs_len ⊢
                  rw [List.getElem?_append_right (by rw [hs_len]; omega)]
                  have hidx : (textStart row - (row.send.iss.val + 1) + k) -
                      (sendStream (entries last.log)).length = k - row.send_buffer.len.val := by
                    rw [hs_len]; omega
                  rw [hidx]
                  have h1 := ringByteAt_eq_of_ringBytes_getElem? (bufLaw laws) row0'.send_buffer hwf_sbuf' (by rw [hlen_eq]; omega)
                  rw [← h1.2, tcpOcts_getD _ _ (by rw [hrb'_len, hlen_eq]; omega),
                      List.getD_eq_getElem?_getD, hrb', List.getElem?_append_right (by rw [hrb0_len]; exact hge0),
                      hrb0_len, List.getElem?_eq_getElem hdk]
                  simp [tcpOcts, List.getElem?_map, List.getElem?_eq_getElem hdk]
            case recv_buf_bytes =>
              change TcpLayerTopFrame.Fld.holds _ _ _ _ row0' last' .recv_buf_bytes
              exact fun _ hne => by
                rw [hent_eq, hproto_eq, hr_recv, hr_rbuf, hr_rcold, receivedStream_snoc_nonReceive _ (fun _ _ h => by dsimp only [ent] at h; cases h)]
                exact hmatch0.recv_buf_bytes hft (hr_state ▸ hne)
            case rx_urgent_floor =>
              change TcpLayerTopFrame.Fld.holds _ _ _ _ row0' last' .rx_urgent_floor
              exact fun _ hne hnf => by
                rw [hproto_eq, hent_eq, hr_recv, hr_rcold,
                    receivedStream_snoc_nonReceive _ (fun _ _ h => by dsimp only [ent] at h; cases h)]
                exact hmatch0.rx_urgent_floor hft (hr_state ▸ hne) (hr_recv ▸ hnf)
          obtain ⟨hallowed, hclock', hqueue', hreads', hrows', hnb', hdue', hot'⟩ :=
            live_dataUser_step_invs (hr_isn := by rw [hrow'_eq]) (hr_chosen := by rw [hrow'_eq])
              (hr_ka_owed := by rw [hrow'_eq]) (hr_ka_from := by rw [hrow'_eq]) (hr_lka := by rw [hrow'_eq])
              hrel.clock_inv hrel.host_queue hicmp hreads hrows hnb hdue
              now now1 nm row row0' init last ent hent_du hnow1_val rfl hslot hg hcl hsplit_c hmatch0
              h2_clk' h2_owed' h2_start' h2_len' h2_key' h2_turn' h2_rep' h2_adv' h2_dm' h2_da'
              h2_cnt' h2_other' hrow'_at (by rw [hrow'_eq])
              hr_state hr_gen hr_ends hr_bound hr_agreed (by rw [hrow'_eq]) hr_timers
              (by rw [hrow'_eq]) (by rw [hrow'_eq]) hr_reset hr_reports
              (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) hr_now hdef'
              (fun _ => hr_owes) (fun x => by rw [hr_ack]; exact x)
              (fun hel => by
                unfold IdleEligibleOrUserTimeoutActive at hel ⊢
                rw [show row0'.idle = row.idle from by rw [hrow'_eq],
                    show row0'.keep_alive_at = row.keep_alive_at from by rw [hrow'_eq],
                    show row0'.keep_alive_ms = row.keep_alive_ms from by rw [hrow'_eq],
                    show row0'.keep_alive_owed = row.keep_alive_owed from by rw [hrow'_eq],
                    hr_state, hr_max, hr_una, hr_iss,
                    show row0'.user_timeout_at = row.user_timeout_at from by rw [hrow'_eq],
                    show row0'.user_timeout_ms = row.user_timeout_ms from by rw [hrow'_eq],
                    show row0'.send.window = row.send.window from by rw [hrow'_eq],
                    show row0'.probe_answered = row.probe_answered from by rw [hrow'_eq],
                    show row0'.probes_unanswered = row.probes_unanswered from by rw [hrow'_eq]]
                exact hel)
              hr_iss hr_una hr_next hr_max hr_fin hr_rto
              (by
                obtain ⟨e1, e1b, e2, e3, -⟩ := hnb.idle_deadlines_exact nm.row row hslot
                refine ⟨by rw [hr_timers, show row0'.keep_alive_at = row.keep_alive_at from by rw [hrow'_eq],
                    show row0'.user_timeout_at = row.user_timeout_at from by rw [hrow'_eq]]; exact e1,
                  fun hka => by rw [show row0'.keep_alive_owed = row.keep_alive_owed from by rw [hrow'_eq]]; exact e1b (by rw [← show row0'.keep_alive_ms = row.keep_alive_ms from by rw [hrow'_eq]]; exact hka),
                  fun hoff => by rw [show row0'.keep_alive_at = row.keep_alive_at from by rw [hrow'_eq],
                    show row0'.user_timeout_at = row.user_timeout_at from by rw [hrow'_eq],
                    show row0'.keep_alive_owed = row.keep_alive_owed from by rw [hrow'_eq]]; exact e2 (by rw [← show row0'.idle = row.idle from by rw [hrow'_eq]]; exact hoff),
                  fun hon => ?_⟩
                obtain ⟨ek, eu⟩ := e3 (by rw [← show row0'.idle = row.idle from by rw [hrow'_eq]]; exact hon)
                refine ⟨?_, ?_⟩
                · unfold keepAliveDeadline at ek ⊢
                  rw [show row0'.keep_alive_at = row.keep_alive_at from by rw [hrow'_eq], hr_state,
                      show row0'.keep_alive_owed = row.keep_alive_owed from by rw [hrow'_eq],
                      show row0'.keep_alive_ms = row.keep_alive_ms from by rw [hrow'_eq], hr_max, hr_una,
                      show row0'.keep_alive_from = row.keep_alive_from from by rw [hrow'_eq],
                      show row0'.probes_unanswered = row.probes_unanswered from by rw [hrow'_eq], hr_rto,
                      show row0'.last_keep_alive = row.last_keep_alive from by rw [hrow'_eq]]; exact ek
                · unfold userTimeoutDeadline at eu ⊢
                  rw [show row0'.user_timeout_at = row.user_timeout_at from by rw [hrow'_eq], hr_state,
                      show row0'.probe_answered = row.probe_answered from by rw [hrow'_eq],
                      show row0'.user_timeout_ms = row.user_timeout_ms from by rw [hrow'_eq],
                      show row0'.send.window = row.send.window from by rw [hrow'_eq], hr_iss, hr_una, hr_max,
                      show row0'.outstanding_since = row.outstanding_since from by rw [hrow'_eq],
                      show row0'.keep_alive_ms = row.keep_alive_ms from by rw [hrow'_eq],
                      show row0'.probes_unanswered = row.probes_unanswered from by rw [hrow'_eq],
                      show row0'.last_heard = row.last_heard from by rw [hrow'_eq],
                      show row0'.keep_alive_from = row.keep_alive_from from by rw [hrow'_eq], hr_rto]; exact eu)
              (by rw [show row0'.rtt_config = row.rtt_config from by rw [hrow'_eq]]; exact hnb.rtt_min_floor nm.row row hslot)
              (by rw [hlen', show row0.send_buffer.len = row.send_buffer.len from rfl]; omega)
              (fun _ => Or.inr hr_owes) hcold'
              (by rw [hr_rbuf]; exact hrows.rx_shift_eq nm.row row hslot)
              (by rw [hr_rbuf])
              (by
                rw [hr_state, hr_fin, hr_recv, hr_rbuf, hr_early, hr_agreed, hr_max, hr_iss]
                exact hrows.pre_sync_clean nm.row row hslot)
              (by rw [hr_state, hr_recv]; exact hrows.est_recv_fin nm.row row hslot)
              (fun _ => by rw [hr_max, hr_ts, hr_fin, hfin_none, hlen', show row0.send_buffer.len = row.send_buffer.len from rfl]; simp; omega)
              htr_ok hmatch' (by
                refine ⟨by rw [hr_rbuf]; exact hwf0.recv_ring, hwf_sbuf',
                  by rw [hr_rbuf]; exact hwf0.recv_storage,
                  by rw [hscap']; exact hwf0.send_storage,
                  by rw [hr_early]; exact hwf0.early_rows,
                  by rw [show row0'.sacked = row.sacked from by rw [hrow'_eq]]; exact hwf0.sacked_rows,
                  by
                    have hsack_eq : row0'.sacked = row.sacked := by rw [hrow'_eq]
                    unfold TcpLayerSackInv.SackBoardInv
                    rw [hsack_eq, show row0'.incarnation.send.una = row.incarnation.send.una from hr_una,
                      show row0'.incarnation.send.max = row.incarnation.send.max from hr_max]
                    exact hwf0.sack_board,
                  by rw [hr_early, hr_recv, hr_rbuf]; exact hwf0.early_runs,
                  by rw [show row0'.ack_delay_ms = row.ack_delay_ms from by rw [hrow'_eq]]; exact hwf0.ack_delay_le,
                  by rw [show row0'.challenge = row.challenge from by rw [hrow'_eq],
                      show row0'.settings = row.settings from by rw [hrow'_eq]]; exact hwf0.challenge_le,
                  by rw [show row0'.keep_alive_ms = row.keep_alive_ms from by rw [hrow'_eq]]; exact hwf0.keep_alive_ms_ok,
                  by rw [show row0'.user_timeout_ms = row.user_timeout_ms from by rw [hrow'_eq]]; exact hwf0.user_timeout_ms_ok,
                  by rw [show row0'.idle = row.idle from by rw [hrow'_eq],
                         show row0'.keep_alive_ms = row.keep_alive_ms from by rw [hrow'_eq],
                         show row0'.user_timeout_ms = row.user_timeout_ms from by rw [hrow'_eq]]
                     exact hwf0.idle_off_iff,
                  fun hst => by rw [hr_state] at hst; exact absurd hst hcl,
                  fun hst => by rw [hr_state] at hst; exact False.elim (by rcases hst_ok with h | h | h | h <;> rw [show row.state = _ from h] at hst <;> cases hst),
                  fun _ => ⟨by rw [hr_iss]; exact hfw.iss_min,
                    by rw [hr_iss, hr_una]; exact hfw.iss_le_una,
                    by rw [hr_una, hr_next]; exact hfw.una_le_next,
                    by rw [hr_next, hr_max]; exact hfw.next_le_max,
                    by rw [hr_max]; exact hfw.max_lt_limit,
                    ⟨by rw [hr_max, hr_una, hr_fin]; exact hfw.send_room.1, by
                      -- SEND succeeded only below `Conn::send_past_limit`: the queue ends within its
                      -- capacity of SND.UNA + 1, and `isnRoom` is at most CYCLE.
                      have hlim' : row.send.una.val + ((bufLaw laws).view row.send_buffer.storage).length + 4 +
                          seq.CYCLE.val < seq.LIMIT.val := hlim_ok
                      have hroom' : data.length ≤
                          ((bufLaw laws).view row.send_buffer.storage).length - row.send_buffer.len.val := hroom_ok
                      have hiu : row.send.iss.val ≤ row.send.una.val := hfw.iss_le_una
                      have hlc : row.send_buffer.len.val ≤ ((bufLaw laws).view row.send_buffer.storage).length :=
                        hwf0.send_ring.2.1
                      have hcy := isnRoom_le row0'
                      unfold sendEnd textStart
                      rw [hr_iss, hr_una, hr_fin, hfin_none, hlen',
                        show row0.send_buffer.len = row.send_buffer.len from rfl]
                      dsimp only
                      omega⟩,
                    by rw [show row0'.send.window = row.send.window from by rw [hrow'_eq]]; exact hfw.send_window_limit,
                    by rw [show row0'.send.max_window = row.send.max_window from by rw [hrow'_eq]]; exact hfw.max_window_limit,
                    by rw [hr_agreed]; exact hfw.send_shift_le,
                    by rw [hr_agreed]; exact hfw.receive_shift_le,
                    by rw [hr_recv]; exact receiveBounds.irs_min,
                    by rw [hr_recv]; exact receiveBounds.irs_le_next,
                    by rw [hr_recv]; exact receiveBounds.next_le_edge,
                    by rw [hr_recv]; exact receiveBounds.window_limit,
                    by rw [hr_recv, hr_agreed]; exact receiveBounds.window_fits_shift,
                    by rw [hr_recv]; exact receiveBounds.edge_lt_limit,
                    by rw [show row0'.rtt_config = row.rtt_config from by rw [hrow'_eq]]; exact rttBounds.config_valid,
                    by rw [show row0'.rtt = row.rtt from by rw [hrow'_eq]]; exact rttBounds.estimate_bounded,
                    by rw [hr_rto]; exact rttBounds.rto_min,
                    by rw [hr_rto]; exact rttBounds.rto_max,
                    by rw [show row0'.keep_alive_from = row.keep_alive_from from by rw [hrow'_eq], hr_now]
                       exact Nat.le_trans clocks.keep_alive_from hnow_mono,
                    by rw [show row0'.retrans = row.retrans from by rw [hrow'_eq], hr_now]
                       exact Nat.le_trans clocks.una_since hnow_mono,
                    by rw [show row0'.outstanding_since = row.outstanding_since from by rw [hrow'_eq], hr_now]
                       exact Nat.le_trans clocks.outstanding_since hnow_mono,
                    by rw [show row0'.last_heard = row.last_heard from by rw [hrow'_eq], hr_now]
                       exact Nat.le_trans clocks.last_heard hnow_mono,
                    by unfold TxChecksumAndMtuOk
                       rw [hr_ends, show row0'.tx_base_sum = row.tx_base_sum from by rw [hrow'_eq],
                           show row0'.tx_max_len = row.tx_max_len from by rw [hrow'_eq]]
                       exact ((hrows.connected hslot hft).tx_checksum_mtu),
                    by rw [show row0'.congestion = row.congestion from by rw [hrow'_eq],
                           show row0'.cc = row.cc from by rw [hrow'_eq]]
                       exact ((hrows.connected hslot hft).congestion_wf),
                    (fun at' hfin_s => by rw [hr_fin, hfin_none] at hfin_s; cases hfin_s),
                    by rw [hr_recv, hr_rbuf]; exact ((hrows.connected hslot hft).window_storage),
                    by rw [show row0'.retrans = row.retrans from by rw [hrow'_eq], hr_now]
                       exact ((hrows.connected hslot hft).probe_since).imp id (fun h => Nat.le_trans h hnow_mono),
                    by rw [hr_gen]; exact hgen_pos⟩⟩)
          obtain ⟨hkept', hat'⟩ := kept_snoc_call_send hrel.kept t nm urgent data out out hallowed
          have hlogE : entries last'.log = entries last.log ++ [ent] := by
            have hlog_eq : last'.log = last.log ++ [.entry ent] := by
              unfold Conn.log; simp [last', List.append_assoc]
            rw [hlog_eq, entries_snoc_entry]
          have hproto' : last'.proto = last.proto := by
            change proj (entries last'.log) = proj (entries last.log)
            rw [hlogE]
            exact TcpLayerTopDataUserHelpers.proj_snoc_dataUser _ hent_du
          have hrecs : TcpLayerTopRowsInvPlus.RecordsInv laws s cs →
              TcpLayerTopRowsInvPlus.RecordsInv laws s2
                (fun n => if n = tcpNameId nm then init ++ [last'] else cs n) := by
            intro hrec
            refine TcpLayerTopRowsInvPlus.recordsInv_step hrec h2_cnt' h2_other'
              (fun n hn => ite_eq_right (by rw [← hrec_id]; exact hn)) hslot hrow'_at ?_
            intro old
            have hid' : slotRecordId nm.row row0' = tcpNameId nm := by
              rw [TcpLayerTopRowsInvPlusSteps.recordId_of_generation (hr_gen)]; exact hrec_id
            rw [hrec_id, hsplit_c] at old
            have key : ∀ L, L = init ++ [last'] → TcpLayerTopRowsInvPlus.LastRecords (runsLaw laws) row0' L := by
              intro L hL
              subst hL
              exact old.of_snoc (TcpLayerTopRowsInvPlus.ReopenKept.of_same (by rw [hrow'_eq]) (by rw [hrow'_eq])
                (by rw [hrow'_eq]; exact hnow_mono))
                (fun rr => TcpLayerTopRowsInvPlusSteps.rowRecords_of_snoc_dataUser
                  (iwRow := fun h => TcpLayerTopRowIwCount.IwCount.of_pre h (by rw [hrow'_eq]; exact id)
                    (by rw [hrow'_eq]) (by rw [hrow'_eq]) (fun _ => Or.inl hfin_none)
                    (fun b => by
                      rw [send_data_iw_kept _ _ (bufLaw laws) row0 row0' data urgent _ hwf0.send_ring hsd0]
                      exact b)
                    (by rw [hrow'_eq]) (by rw [hrow'_eq]; exact fun a b => ⟨a, b⟩)
                    (TcpLayerTopRowIwCount.IwLogKept.rfl _) (by rw [hrow'_eq]; exact id))
                  (ltRow := fun h => TcpLayerTopRowIwCount.LtCredit.of_same h (by rw [hrow'_eq]; exact id)
                    (by rw [hrow'_eq]) (TcpLayerTopRowIwCount.LtLogKept.rfl _) (by rw [hrow'_eq]; exact id))
                  (rxtEq := by rw [hrow'_eq]) (fsaEq := by rw [hrow'_eq]) (advisedKept := fun _ a s => ⟨by rw [hrow'_eq] at a; exact a, by rw [hrow'_eq] at s; exact s⟩) (opened := by rw [hrow'_eq]) (persist := by rw [hrow'_eq]) (resendEq := by rw [hrow'_eq]) (creditEq := by rw [hrow'_eq]) (limitedEq := fun h h0 => h (hlim'.symm.trans h0)) (budgetEq := by rw [hrow'_eq]) (sentEq := by rw [hrow'_eq]) (partialEq := by rw [hrow'_eq]) (cursor := fun o => TcpLayerTopRowReads.timeoutResendCursor_of_same o (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq])) rr hent_du (by rw [hrow'_eq]) (by rw [hrow'_eq])
                  (by rw [hrow'_eq]) (by rw [hrow'_eq])
                  ⟨by rw [hrow'_eq], by rw [hrow'_eq], by rw [hrow'_eq],
                   by rw [hrow'_eq], by rw [hrow'_eq], by rw [hrow'_eq],
                   by rw [hrow'_eq], by rw [hrow'_eq]⟩
                  (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq])
                  (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]; exact hnow_mono) (by rw [hrow'_eq])
                  (fun oldF => TcpLayerTopRowReads.synSent_of_same oldF (fun h0 => by rw [hrow'_eq]; exact h0) (fun h0 => by rw [hrow'_eq]; exact h0) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq])
                    (fun o => by rw [hproto']; exact o) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]; exact hnow_mono) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq])
                    (fun b => by rw [hproto']; exact b) (by rw [hrow'_eq]) (by rw [hrow'_eq])
                    (fun o => by rw [hproto']; exact TcpLayerTopRowReads.ourSynIss_of_send o (by rw [hrow'_eq]))
                    (by rw [hrow'_eq]) (by rw [hrow'_eq])
                    (fun h => by rw [hrow'_eq]; exact h) (fun h => by rw [hrow'_eq]; exact h)
                    (fun h => by rw [hrow'_eq]; exact h)
                    (fun _ h => by rw [hrow'_eq]; exact h))
                  (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) rfl hlogE
                  (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq])
                  (by rw [hrow'_eq]) (by rw [hrow'_eq]) (fun h => by rw [hrow'_eq]; exact h)
                  (by rw [hrow'_eq]) (by rw [hrow'_eq]; rfl) (by rw [hrow'_eq]) (by rw [hrow'_eq])
                  (fun _ => TcpLayerTopRowReads.closingNoText_of_not_closing (by
                    intro hcl; rw [hr_state] at hcl
                    rcases hst_ok with h | h | h | h <;> rw [show row.state = _ from h] at hcl <;> cases hcl))
                  (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]))
            exact key _ (ite_eq_left hid')
          exact ⟨(.Taken, out), s2, [ev], hcall_ok,
            ⟨hkept', hclock', hqueue', ⟨_, hreads', hrows', hnb', hdue'⟩,
              hrel.no_wire_close.appendCalls (NoWireClose.conn (by intro _ equal; simp [ent] at equal)), hrel.no_rtt_cleared.appendCalls (NoRttClearLog.conn (by intro _ equal; simp [ent] at equal)),
              hrel.open_first.appendCalls (NoActiveOpen.conn (by intro _ _ _ _ equal; simp [ent] at equal))⟩, hat', hot',
            _, hreads', hrows', hnb', hdue', hrecs⟩
    · -- Wrong generation -> `.Refused .ConnectionDoesNotExist`, row untouched!
      have ⟨hans, hrow'_same⟩ := hgen_ne hg
      subst hans
      have hrows_all : ∀ i, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s2.rows i =
          mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows i := by
        intro i
        by_cases hi : i = nm.row
        · subst hi; rw [hrow'_same, hrow_s]
        · exact h2_other' i hi
      have ⟨hrel', hat', hot', hR', hRows', hNB', hDue'⟩ := tcpTopRel_snoc_hostRefused_with hrel
        hreads hrows hnb hdue now now1 q
        .ConnectionDoesNotExist .connectionDoesNotExist out (tcpNameId nm) hnow1_val trivial
        ⟨_, hask_send⟩ h2_clk' h2_owed' h2_start' h2_len' h2_key' h2_turn' h2_rep' h2_adv' h2_dm' h2_da'
        h2_cnt' (Or.inl hrows_all)
      exact ⟨(.Refused .ConnectionDoesNotExist, out), s2, _, hcall_ok, hrel', hat', hot',
        cs, hR', hRows', hNB', hDue',
        fun hrec => TcpLayerTopRowsInvPlus.recordsInv_of_rows hrec h2_cnt' hrows_all⟩

#print axioms call_send_records
end TcpLayerTopDataSend
