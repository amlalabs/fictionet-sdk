import TcpLayer.Lemmas.RowsInvPlus.Host.Steps
import TcpLayer.Lemmas.Data.User.Helpers.RowClock
import TcpLayer.Lemmas.Data.Send.HostSendRefused
import TcpLayer.Lemmas.Data.Send.HostSendTaken
import TcpLayer.Lemmas.Data.User.Helpers.TcpTopRelSnocHostRefusedWith
import TcpLayer.Lemmas.Data.User.TcpHostReceiveSpec
import TcpLayer.Effect.Tcp.TcpErrorOf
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

namespace TcpLayerTopDataSend

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}

/-- The host call of an in-place SEND, `Tcp.host_call` on `SendWritten nm |data| urgent`,
on a host whose send room the caller wrote `data` in (`hwrit`: on the live named row,
counting the octets written makes the ring hold its octets then `data`). The RFC
reading reads the SEND of `data`. -/
theorem host_send_records
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (nm : fictionet_interface_streams.tcp.TcpName) (count : Usize)
    (urgent : Bool) (data : Slice U8)
    (hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h) {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hrows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hnb : NotBeforeInv deviceMtu mem laws s cs l) (hdue : DueInv deviceMtu mem laws s cs l)
    (hwrit : ∀ r₁, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok (some r₁) →
      r₁.state ≠ .Closed → TcpEffect.ownsName r₁ nm.generation →
      data.val.length ≤ ((bufLaw laws).view r₁.send_buffer.storage).length - r₁.send_buffer.len.val →
      ∀ lnew : Usize, lnew.val = r₁.send_buffer.len.val + data.val.length →
        ringBytes (bufLaw laws) { r₁.send_buffer with len := lnew } =
          ringBytes (bufLaw laws) r₁.send_buffer ++ data.val) :
    ∃ ans s' es, es = TcpLayerTopRowsInvPlus.sendSteps mem s nm count urgent data
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) (ans, []) ∧
      Tcp.host_call mem s now (.SendWritten nm (Slice.len data) urgent) = ok (ans, s') ∧
      TcpTopRel mem laws config key cookieKey deviceMtu s' (l ++ es)
        (h ++ [.above (.call (.SendWritten nm count urgent, data)), .up (.answer (ans, []))]) ∧
      (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) es ∧
      OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l es
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) ∧
      TcpLayerTopRowsInvPlus.RecordsStep mem laws config key cookieKey deviceMtu s cs s' (l ++ es) := by
  let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
  let t := r.clock l now
  let q : HostQ := (.SendWritten nm count urgent, data)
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
  -- Step 2: `Tcp.host_send`
  have hcnt_ex : ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n :=
    let ⟨n, hc, _⟩ := hrows.count_ok; ⟨n, hc⟩
  have hwf_send : ∀ row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows nm.row = ok (some row) →
      RingWf (bufLaw laws) row.send_buffer := by
    intro row hr
    rw [hs1_rows] at hr
    exact (hrows.slot_wf nm.row row (slotSome_of_row_some laws hcnt_ex hr)).send_ring
  obtain ⟨ans, s2, hsend, _, h2_clk, h2_gen, h2_owed, h2_start, h2_len, h2_key, h2_turn, h2_rep, h2_adv,
    h2_dm, h2_da, h2_ck, h2_am, h2_dev, h2_cnt, h2_other, h2_none, h2_some⟩ :=
    tcp_host_send_spec mem laws s1 now1 nm (Slice.len data) urgent hwf_send
  have hhost : Tcp.host_call mem s now (.SendWritten nm (Slice.len data) urgent) = ok (ans, s2) := by
    simp only [TcpEffect.Tcp.host_call_eq]
    rw [hstep_clk]
    simp only [bind_ok, uncurry_apply_pair]
    exact hsend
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
  have hask_send : tcpReading.above (ups h) (.call q) =
      .call (tcpNameId nm) (.send (tcpOcts data.val) urgent false) := rfl
  -- Case split on slot `nm.row` in `s.rows`
  obtain ⟨o, _, hrow_s, _⟩ := laws.rows.1 s.rows nm.row
  cases o with
  | none =>
    have ⟨hans, hs2_eq⟩ := h2_none (by rw [hs1_rows]; exact hrow_s)
    subst hans
    have hrows_all : ∀ i, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s2.rows i =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i := by
      intro i; rw [hs2_eq, hs1_rows]
    have ⟨hrel', hat', hot', hR', hRows', hNB', hDue'⟩ := tcpTopRel_snoc_hostRefused_with hrel
      hreads hrows hnb hdue now now1 q
      .ConnectionDoesNotExist .connectionDoesNotExist [] (tcpNameId nm) hnow1_val trivial
      ⟨_, hask_send⟩ (fun asked => nomatch hask_send.symm.trans asked) h2_clk' h2_owed' h2_start' h2_len' h2_key' h2_turn' h2_rep' h2_adv' h2_dm' h2_da'
      h2_cnt' (Or.inl hrows_all)
    exact ⟨.Refused .ConnectionDoesNotExist, s2, _,
      (by simp only [TcpLayerTopRowsInvPlus.sendSteps, TcpLayerTopRowsInvPlus.liveRow, TcpLayerTopRowsInvPlus.namedRow_none hrow_s,
        Option.filter_none]; rfl), hhost, hrel', hat', hot',
      cs, hR', hRows', hNB', hDue',
      fun hrec => TcpLayerTopRowsInvPlus.recordsInv_of_rows hrec h2_cnt' hrows_all⟩
  | some row =>
    have hslot : SlotSome mem s nm.row row := slotSome_of_row_some laws hcnt_ex hrow_s
    obtain ⟨hgen_ne, hgen_eq⟩ := h2_some row (by rw [hs1_rows]; exact hrow_s)
    by_cases owned : TcpEffect.ownsName row nm.generation
    · -- Matching generation!
      obtain ⟨res, row', hsd, hrow'_at, hres_ok, hres_err⟩ := hgen_eq owned
      set now' : U64 := if now1 > row.now then now1 else row.now
      set row0 : conn.Conn Bf Rn := { row with now := now' }
      have hwf0 := hrows.slot_wf nm.row row hslot
      obtain ⟨res0, row0', hsd0, hwf_sbuf', hscap', hdef', hlim', herr_spec, hok_spec⟩ :=
        user_send_written_spec
          mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst
          (bufLaw laws) row0 (Slice.len data) urgent hwf0.send_ring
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
          cases e <;> simp [TcpEffect.tcp_error_of_eq] at hte_eq <;> subst hte_eq <;>
            first | exact ⟨.connectionDoesNotExist, trivial⟩
                  | exact ⟨.connectionClosing, trivial⟩
                  | exact ⟨.connectionAlreadyExists, trivial⟩
                  | exact ⟨.remoteSocketUnspecified, trivial⟩
                  | exact ⟨.invalidRemote, trivial⟩
                  | exact ⟨.insufficientResources, trivial⟩
                  | exact ⟨.connectionReset, trivial⟩
                  | exact ⟨.connectionRefused, trivial⟩
                  | exact ⟨.connectionTimedOut, trivial⟩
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
            (∀ i, i ≠ i0 → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s2.rows i =
              mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i) ∧
            mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s2.rows i0 =
              ok (some { row_cl with now := if now1 > row_cl.now then now1 else row_cl.now }) :=
          ⟨nm.row, row, hslot, hcl, h2_other', by
            show mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s2.rows nm.row = ok (some row0)
            rw [← hrow'_eq]; exact hrow'_at⟩
        have ⟨hrel', hat', hot', hR', hRows', hNB', hDue'⟩ := tcpTopRel_snoc_hostRefused_with hrel
          hreads hrows hnb hdue now now1 q
          te why [] (tcpNameId nm) hnow1_val hwhy_m ⟨_, hask_send⟩ (fun asked => nomatch hask_send.symm.trans asked)
          h2_clk' h2_owed' h2_start' h2_len' h2_key' h2_turn' h2_rep' h2_adv' h2_dm' h2_da'
          h2_cnt' (Or.inr hrows_cl)
        exact ⟨.Refused te, s2, _,
          (by simp only [TcpLayerTopRowsInvPlus.sendSteps, TcpLayerTopRowsInvPlus.liveRow_closed hrow_s hcl,
            TcpLayerTopRowsInvPlus.refusedSteps_of hwhy_m]; rfl), hhost, hrel', hat', hot',
          cs, hR', hRows', hNB', hDue',
          fun hrec => TcpLayerTopRowsInvPlus.recordsInv_gone (row' := row0) hrec h2_cnt' h2_other' hslot
            (by rw [← hrow'_eq]; exact hrow'_at) (by show ¬ HasFourTuple row.state; rw [hcl]; exact id)
            (fun _ _ => rfl)⟩
      · -- Live non-Closed row (`row.state ≠ .Closed`)!
        have hrec_id : slotRecordId nm.row row = tcpNameId nm := by
          unfold slotRecordId tcpNameId; rw [owned.1]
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
            EndpointTraceUntimed (tcpLocalConfigOf (config.receive_bytes (tcpNameId nm)) deviceMtu) key net 0 tcpEndpointConfig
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
        have hnow_le1 : row.now.val ≤ now1.val := by
          have before := hrel.clock_inv.row_now_le nm.row row hslot
          rw [hnow1_val]
          exact Nat.le_trans before (Nat.le_max_right _ _)
        obtain ⟨hnow_mono, hnow_le⟩ := row_clock_bounds hnow_le1
        cases res0 with
        | Err e =>
          obtain ⟨te, told, rfl⟩ := hres_err e rfl
          obtain ⟨es, named, after⟩ := send_refused_live_step now nm count urgent data hrel hreads hrows hnb hdue hnow1_val
            h2_clk' h2_owed' h2_start' h2_len' h2_key' h2_turn' h2_rep' h2_adv' h2_dm' h2_da'
            h2_cnt' h2_other' hslot owned hcl hsd0 hrow'_at hrec_id hmatch0 hgen_pos hsplit_c
            hlast_tr hlast_time hnow_mono hnow_le e rfl told
          exact ⟨_, _, es, named, hhost, after⟩
        | Ok u =>
          cases u
          exact host_send_live_taken now nm count urgent data hrel hreads hrows hnb hdue hnow1_val hhost
            h2_clk' h2_owed' h2_start' h2_len' h2_key' h2_turn' h2_rep' h2_adv' h2_dm' h2_da'
            h2_cnt' h2_other' hslot owned hcl hsd0 hrow'_at hrec_id hmatch0 hgen_pos hsplit_c
            hlast_tr hlast_time hnow_mono hnow_le hwrit hrow_s hres_ok rfl
    · -- Stale name -> `.Refused .ConnectionDoesNotExist`, row untouched!
      have ⟨hans, hrow'_same⟩ := hgen_ne owned
      subst hans
      have hrows_all : ∀ i, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s2.rows i =
          mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i := by
        intro i
        by_cases hi : i = nm.row
        · subst hi; rw [hrow'_same, hrow_s]
        · exact h2_other' i hi
      have ⟨hrel', hat', hot', hR', hRows', hNB', hDue'⟩ := tcpTopRel_snoc_hostRefused_with hrel
        hreads hrows hnb hdue now now1 q
        .ConnectionDoesNotExist .connectionDoesNotExist [] (tcpNameId nm) hnow1_val trivial
        ⟨_, hask_send⟩ (fun asked => nomatch hask_send.symm.trans asked) h2_clk' h2_owed' h2_start' h2_len' h2_key' h2_turn' h2_rep' h2_adv' h2_dm' h2_da'
        h2_cnt' (Or.inl hrows_all)
      exact ⟨.Refused .ConnectionDoesNotExist, s2, _,
        (by simp only [TcpLayerTopRowsInvPlus.sendSteps, TcpLayerTopRowsInvPlus.liveRow, TcpLayerTopRowsInvPlus.namedRow_stale hrow_s owned,
          Option.filter_none]; rfl), hhost, hrel', hat', hot',
        cs, hR', hRows', hNB', hDue',
        fun hrec => TcpLayerTopRowsInvPlus.recordsInv_of_rows hrec h2_cnt' hrows_all⟩

#print axioms host_send_records

end TcpLayerTopDataSend
