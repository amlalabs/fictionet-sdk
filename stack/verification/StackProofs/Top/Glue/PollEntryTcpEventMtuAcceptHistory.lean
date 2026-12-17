import StackProofs.Top.Glue.PollEntryTcpEventMtuFresh
import StackProofs.Top.Glue.PollEntryTcpEventMtuListenHost
import TcpLayer.Lemmas.Handshake.Arrive.ListenSyn.Step
import TcpLayer.Lemmas.Handshake.Arrive.ListenSyn.Row.Wf
import TcpLayer.Lemmas.Handshake.Arrive.ListenSyn.Accept.ListenSynAcceptResult
import TcpLayer.Lemmas.Handshake.Listen.MssUsable
import TcpLayer.Lemmas.Handshake.Listen.SynTrace.AcceptSynShiftOn
import TcpLayer.Lemmas.Handshake.Arrive.ListenSyn.Row.Match.AcceptSynRowMatchesIncCore
import TcpLayer.Lemmas.RowsInvPlus.Arrive.LastRecordsAcceptSyn
import TcpLayer.Effect.Arrive.HandshakeWaiter

/-! Helpers for passive SYN accept under `TcpEventMtuOpenRel`:
1. `mtu_arrive_listen_syn_native`: runs native `Tcp.take_with_mtu` at any
   nonzero live device MTU `curMtu = effectiveMtu initMtu dynLog ≠ 0#u32`,
   returning `accept_syn_with_mtu` at `curMtu`, exact state frames, and
   `receive_mss = TcpEffect.deviceMss (swapNet net) curMtu`.
2. `MtuHostReads`/`MtuRowsInv` history queries (`mtu_listen_clean_of_history`,
   `mtu_inc_entries_time_le_of_host_le`, `mtu_recordAt_listen`,
   `mtu_mem_held_tcbs_iff`, `mtu_mem_held_listening_iff`).
3. `mtu_accept_syn_row_wf`, `mtu_accepted_syn_row_frame`, and
   `mtu_listen_syn_notBefore_due` for `MtuRowsInv`/`MtuNotBeforeInv`/`MtuDueInv`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_tcp fictionet_stack
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowsInvPlus TcpLayerTopJoin
open TcpLayerTopHandshakeArriveListenSyn
open TcpLayerTopHandshakeListenSynTrace (ListenEntryOk)
open TcpLayerScoreboard (ok_inj)

set_option autoImplicit false

namespace StackGlue.Poll

section ListenSynHelpers

variable {M Bf Rn Rw Ow : Type}

/-- Native listener SYN acceptance at any nonzero live `curMtu = effectiveMtu initMtu dynLog`:
bypasses the `device_mtu = 0` fast path directly into `take_general_with_mtu` and returns
the accepted `SynReceived` row with `receive_mss = deviceMss (swapNet net) curMtu`. -/
theorem mtu_listen_clean_of_history {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {receiveBytes : Usize} {key : Std.Array U8 32#usize}
    {incMtuAt : Nat → U32} {deviceMtu : U32}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn}
    {inc : Inc Msg} {init : List (Inc Msg)}
    {staleOffer : Inc Msg → Nat → List (Option Bool)} {handedOff : Inc Msg → Bool}
    (matched : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm row inc)
    (state : row.state = .Listen)
    (reads : MtuRecReads receiveBytes key incMtuAt (subLog nm (toHostLog l)) (init ++ [inc])
      staleOffer handedOff) :
    TcpLayerTopHandshakeListenSynTrace.ListenClean l nm row.bound inc := by
  obtain ⟨_, _, quiet, _, entriesClean, tagsClean⟩ := matched.listen_sync state
  have hent_ok : ∀ e ∈ entries inc.log, ListenEntryOk row.bound e := by
    intro e he; have known := entriesClean e he
    cases e with
    | user _ call => cases call with | receive data => cases data <;> exact known | _ => exact known
    | refused _ call _ => cases call <;> exact known
    | _ => exact known
  have hno_addr : ∀ e ∈ inc.own, e.addressed = false ∧ e.ends = none := by
    intro e member
    let tagged := subLog nm (toHostLog l)
    let prior := (init.map fun c => c.own).flatten
    have events : tagged.map Tagged.ev = prior ++ inc.own := by
      simpa [tagged, prior, List.map_append, List.flatten_append] using reads.2.2.2.2.2.1
    obtain ⟨k, inOwn, indexed⟩ := List.getElem_of_mem member
    let i := prior.length + k
    have inLog : i < tagged.length := by
      have lengths := congrArg List.length events; simp [i] at lengths ⊢; omega
    have read : tagged[i]? = some tagged[i] := List.getElem?_eq_getElem inLog
    obtain ⟨_, _, tagOk⟩ := reads.2.2.2.2.2.2.2.1 i tagged[i] read
    have same : tagged[i].ev = e := by
      have mapped : (tagged.map Tagged.ev)[i]? = some tagged[i].ev := by rw [List.getElem?_map, read]; rfl
      rw [events, List.getElem?_append_right (by dsimp [i]; omega)] at mapped
      simp only [i, Nat.add_sub_cancel_left] at mapped
      rw [List.getElem?_eq_getElem inOwn, indexed, Option.some.injEq] at mapped; exact mapped.symm
    have noPair : tagged[i].pair = none := by
      apply tagsClean
      have offset : tagged.length - inc.own.length = prior.length := by
        have lengths := congrArg List.length events; simp at lengths; omega
      change tagged[i] ∈ tagged.drop (tagged.length - inc.own.length)
      rw [offset]; apply List.mem_of_getElem? (i := k); rw [List.getElem?_drop]; exact read
    have unaddressed : e.addressed = false := by
      cases addressed : e.addressed with
      | false => rfl
      | true => exfalso; have := tagOk.2.1 (by rwa [same]); rw [noPair] at this; cases this
    have noEnds : e.ends = none := by
      cases e with
      | entry ent => cases ent <;> simp [Ev.ends, Ev.addressed] at unaddressed ⊢
      | rebuilt ent => cases ent <;> simp [Ev.ends, Ev.addressed] at unaddressed ⊢
      | dropped _ _ _ => simp [Ev.addressed] at unaddressed
      | reset _ _ _ => simp [Ev.addressed] at unaddressed
    exact ⟨unaddressed, noEnds⟩
  exact ⟨quiet, hno_addr, hent_ok, tagsClean⟩

private theorem mem_entries_time_local : ∀ (xs : List (Ev Msg)) (e : Entry Msg),
    e ∈ entries xs → ∃ x ∈ xs, x.time = some e.time
  | [], _, h => by simp [entries] at h
  | .entry ent :: rest, e, h => by
    simp only [entries, List.mem_cons] at h
    rcases h with rfl | hr
    · exact ⟨.entry e, List.mem_cons_self, rfl⟩
    · obtain ⟨x, hx, hxt⟩ := mem_entries_time_local rest e hr
      exact ⟨x, List.mem_cons_of_mem _ hx, hxt⟩
  | .dropped _ _ _ :: rest, e, h => by
    simp only [entries] at h
    obtain ⟨x, hx, hxt⟩ := mem_entries_time_local rest e h
    exact ⟨x, List.mem_cons_of_mem _ hx, hxt⟩
  | .reset t0 s0 e0 :: rest, e, h => by
    simp only [entries, List.mem_cons] at h
    rcases h with rfl | hr
    · exact ⟨.reset t0 s0 e0, List.mem_cons_self, rfl⟩
    · obtain ⟨x, hx, hxt⟩ := mem_entries_time_local rest e hr
      exact ⟨x, List.mem_cons_of_mem _ hx, hxt⟩
  | .rebuilt ent :: rest, e, h => by
    simp only [entries, List.mem_cons] at h
    rcases h with rfl | hr
    · exact ⟨.rebuilt e, List.mem_cons_self, rfl⟩
    · obtain ⟨x, hx, hxt⟩ := mem_entries_time_local rest e hr
      exact ⟨x, List.mem_cons_of_mem _ hx, hxt⟩

theorem mtu_inc_entries_time_le_of_host_le {receiveBytes : Usize} {key : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {incMtu : Nat → Nat → U32} {evMtu : Nat → U32}
    {log : List (HostEv Msg)} {cs : Nat → List (Inc Msg)} {t nm : Nat} {inc : Inc Msg}
    (hreads : MtuHostReads receiveBytes key cookieKey incMtu evMtu log cs)
    (hle : ∀ a ∈ log, ∀ ta, a.time = some ta → ta ≤ t)
    (hnm : nm ∈ names log) (hinc : inc ∈ cs nm) :
    ∀ e ∈ entries inc.log, e.time ≤ t := by
  obtain ⟨⟨c0, rest0, hcs0, _, hcar0⟩, hlk, _, hre, _, hflat, _, _, hok⟩ := hreads.1 nm hnm
  have hown_le : ∀ d ∈ cs nm, ∀ ev ∈ d.own, ∀ ta, ev.time = some ta → ta ≤ t := by
    intro d hd ev hev ta hta
    have hmem_flat : ev ∈ (cs nm |>.map fun u => u.own).flatten :=
      List.mem_flatten.mpr ⟨d.own, List.mem_map_of_mem hd, hev⟩
    rw [← hflat] at hmem_flat
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hmem_flat
    exact hle (.conn nm x) (HostCalls.Uniq.mem_subLog hx) ta hta
  have networks : ∀ d ∈ cs nm, ∃ net, network d.pair = some net := by
    intro d hd
    obtain ⟨idx, hlt, rfl⟩ := List.getElem_of_mem hd
    obtain ⟨net, read, -, -⟩ := hok idx _ (List.getElem?_eq_getElem hlt)
    exact ⟨net, read⟩
  have hstep : ∀ (xs : List (Inc Msg)) (prev : Option (Inc Msg)) (f : Nat → U32),
      TcpProtoSpec.Linked (prev.map Inc.toConn) (xs.map Inc.toConn) →
      MtuIncReopens receiveBytes key f xs →
      (∀ d ∈ xs, ∃ net, network d.pair = some net) →
      (∀ d ∈ xs, ∀ ev ∈ d.own, ∀ ta, ev.time = some ta → ta ≤ t) →
      (∀ c1 rest1, xs = c1 :: rest1 → ∀ ev ∈ c1.carried, ∀ ta, ev.time = some ta → ta ≤ t) →
      ∀ d ∈ xs, ∀ ev ∈ d.log, ∀ ta, ev.time = some ta → ta ≤ t := by
    intro xs
    induction xs with
    | nil => intro _ _ _ _ _ _ _ d hd; cases hd
    | cons a rest ih =>
      intro prev f hlk_x hre_x hok_x hown_x hcar_a
      have ha_log : ∀ ev ∈ a.log, ∀ ta, ev.time = some ta → ta ≤ t := by
        intro ev hev ta hta
        rw [Conn.log, List.mem_append] at hev
        rcases hev with hc | ho
        · exact hcar_a a rest rfl ev hc ta hta
        · exact hown_x a List.mem_cons_self ev ho ta hta
      intro d hd
      rcases List.mem_cons.mp hd with rfl | hrest
      · exact ha_log
      · cases rest with
        | nil => cases hrest
        | cons b rest' =>
          simp only [List.map_cons, TcpProtoSpec.Linked] at hlk_x
          simp only [MtuIncReopens] at hre_x
          have hcar_b : ∀ ev ∈ b.carried, ∀ ta, ev.time = some ta → ta ≤ t := by
            intro ev hev ta hta
            have hfol := hlk_x.1
            cases hst : b.start with
            | fresh => have hc := hfol.2.2; rw [hst] at hc; rw [hc] at hev; cases hev
            | listen =>
              have hc := hfol.2.2; rw [hst] at hc; rw [hc] at hev
              exact ha_log ev (HostCalls.Uniq.mem_listenCarried hev) ta hta
            | reopened =>
              have hc := hfol.2.2; rw [hst] at hc
              obtain ⟨x, y, m, hlast, ⟨_, hcb⟩⟩ := hc
              rw [hcb, reopenCarried, List.mem_append] at hev
              rcases hev with hsetting | hreceived
              · exact ha_log ev (List.mem_of_mem_filter hsetting) ta hta
              rw [List.mem_singleton] at hreceived; subst ev
              obtain ⟨net, hnet⟩ := hok_x a List.mem_cons_self
              obtain ⟨_, _, ⟨x', y', _, hx', _, hopen', hyt, _, _⟩, _, _⟩ := hre_x 0 a b rfl rfl hst net hnet
              have ha_mem : Ev.entry (Entry.received x m) ∈ a.log := List.mem_of_getLast? hlast
              obtain ⟨init1, hsplit⟩ := List.getLast?_eq_some_iff.mp hlast
              have hx_eq : x' = x := by
                have hp_last : a.proto.getLast? = some (.received x) := by
                  rw [Conn.proto_eq, hsplit, HostCalls.Uniq.entries_append, HostCalls.Uniq.proj_append,
                    show proj (entries [.entry (.received x m)]) = [.received x] by rfl, List.getLast?_concat]
                rw [hp_last] at hx'; exact Event.received.inj (Option.some.inj hx').symm
              have hy_eq : y' = y := by
                have hp_b : b.proto = .received y :: proj (entries b.own) := by
                  rw [Conn.proto_eq, Conn.log_eq, hcb, HostCalls.Uniq.entries_append,
                    HostCalls.Uniq.proj_append, reopenCarried_proj]; rfl
                rw [hp_b] at hopen'; exact Event.received.inj (List.cons.inj hopen').1.symm
              have hta_eq : ta = y.t := by simp [Ev.time, Entry.time] at hta; exact hta.symm
              rw [hta_eq, ← hy_eq, hyt, hx_eq]
              exact ha_log (.entry (.received x m)) ha_mem x.t rfl
            | resumed _ =>
              have imp := hfol.2.2; rw [hst] at imp; exact imp.elim
          exact ih (some a) (fun k => f (k + 1)) (by simpa using hlk_x.2)
            (fun idx => hre_x (idx + 1))
            (fun u hu => hok_x u (List.mem_cons_of_mem a hu))
            (fun u hu => hown_x u (List.mem_cons_of_mem a hu))
            (fun c1 rest1 h => by cases h; exact hcar_b) d hrest
  intro e he
  obtain ⟨ev, hev, htime⟩ := mem_entries_time_local inc.log e he
  exact hstep (cs nm) none (incMtu nm) hlk hre networks hown_le
    (fun c1 rest1 h => by rw [hcs0] at h; cases h; intro ev0 hev0; rw [hcar0] at hev0; cases hev0)
    inc hinc ev hev e.time htime

private theorem mtu_current_of_active_row {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {receiveBytes : Usize} {key : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {incMtu : Nat → Nat → U32} {evMtu : Nat → U32}
    {l : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)} {m : U32} {nm : Nat}
    {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hreads : MtuHostReads receiveBytes key cookieKey incMtu evMtu (toHostLog l) cs)
    (hlast : (cs nm).getLast? = some inc)
    (hrm : RowMatchesInc m (bufLaw laws) (runsLaw laws) l nm row inc) :
    current (cs nm) (subLog nm (toHostLog l)).length = some (inc, inc.log) := by
  have hrec := hreads.1 nm hrm.in_names
  have htot : (subLog nm (toHostLog l)).length = TcpLayerTopHandshakeHostLog.totalOwn (cs nm) := by
    simpa [TcpLayerTopHandshakeHostLog.totalOwn] using congrArg List.length hrec.2.2.2.2.2.1
  obtain ⟨init, hsp⟩ := List.getLast?_eq_some_iff.mp hlast
  rw [htot, hsp, TcpLayerTopHandshakeHostLog.current_append_right init [inc] (by simp)
    (by rw [TcpLayerTopHandshakeHostLog.totalOwn_append]; omega)]
  have hsub : TcpLayerTopHandshakeHostLog.totalOwn (init ++ [inc]) -
      TcpLayerTopHandshakeHostLog.totalOwn init = inc.own.length := by
    rw [TcpLayerTopHandshakeHostLog.totalOwn_append, TcpLayerTopHandshakeHostLog.totalOwn_cons,
      TcpLayerTopHandshakeHostLog.totalOwn_nil]; omega
  simp [current, hsub, Conn.log]

theorem mtu_recordAt_listen {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {incMtu : Nat → Nat → U32} {evMtu : Nat → U32}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)}
    {i : Usize} {row : conn.Conn Bf Rn}
    (hreads : MtuHostReads config.receive_bytes key cookieKey incMtu evMtu (toHostLog l) cs)
    (hrows : MtuRowsInv mem laws config key incMtu s cs l)
    (hslot : SlotSome mem s i row) (hlis : row.state = .Listen) :
    recordAt cs (toHostLog l) (slotRecordId i row) =
      ⟨[], [⟨boundToAddr row.bound, UInt16.ofNat row.ends.local_port.val, none⟩]⟩ := by
  obtain ⟨-, inc, hlast, hrm, -⟩ := (hrows.slot_wf i row hslot).listener hlis
  have hcur := mtu_current_of_active_row hreads hlast hrm
  obtain ⟨hl_t, -, -, haw, -⟩ := hrm.listen_sync hlis
  have hph : phase inc.agreed inc.proto = .start := by rw [hrm.phase_eq, rowPhase, hlis]
  unfold recordAt stateOf; rw [hcur, haw]
  change (if ended inc.proto then _ else if phase inc.agreed inc.proto == .start then _ else _) = _
  rw [hrm.not_ended, hph, hl_t]; rfl

theorem mtu_recordAt_tcb {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {incMtu : Nat → Nat → U32} {evMtu : Nat → U32}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)}
    {i : Usize} {row : conn.Conn Bf Rn}
    (hreads : MtuHostReads config.receive_bytes key cookieKey incMtu evMtu (toHostLog l) cs)
    (hrows : MtuRowsInv mem laws config key incMtu s cs l)
    (hslot : SlotSome mem s i row) (hft : HasFourTuple row.state) :
    recordAt cs (toHostLog l) (slotRecordId i row) = ⟨[endsToPair row.ends], []⟩ := by
  obtain ⟨inc, hlast, hrm, -⟩ := ((hrows.slot_wf i row hslot).connected hft).matched
  have hcur := mtu_current_of_active_row hreads hlast hrm
  have hpair : inc.pair = endsToPair row.ends := (hrm.pair_eq hft).symm
  unfold recordAt stateOf; rw [hcur]
  change (if ended inc.proto then _ else if phase inc.agreed inc.proto == .start then _ else _) = _
  rw [hrm.not_ended]
  by_cases hph : phase inc.agreed inc.proto = .start
  · have hst : row.state = .SynSent := by
      have h1 : rowPhase row = .start := hrm.phase_eq.symm.trans hph
      unfold rowPhase at h1
      cases hst : row.state with
      | SynSent => rfl
      | Closed => simp [HasFourTuple, hst] at hft
      | Listen => simp [HasFourTuple, hst] at hft
      | _ => rw [hst] at h1; simp at h1
    have hnl : listens inc.log = false := (hrm.live_sync hft).2 hst
    have hlive := (hrm.live_sync hft).1
    have hph' : phase inc.agreed (proj (entries inc.log)) = .start := hph
    have hany : (entries inc.log).any Entry.openCall = true := by
      unfold connectionLive at hlive
      simp only [hph', bne_self_eq_false, Bool.and_false, Bool.or_false, Bool.and_eq_true] at hlive
      exact hlive.1
    have hao : activeOpen inc.log = true := by
      unfold activeOpen; unfold listens at hnl
      generalize entries inc.log = tr at hany hnl ⊢; unfold lastCall at hnl ⊢
      induction tr using List.reverseRecOn with
      | nil => simp at hany
      | append_singleton tr e ih =>
        rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.filterMap_cons] at hnl ⊢
        cases e with
        | user _ c =>
          cases c with
          | openActive _ _ _ => rfl
          | openPassive _ => simp at hnl
          | _ =>
            simp only [List.any_append, List.any_cons, List.any_nil, Entry.openCall, Bool.or_false] at hany
            exact ih hany hnl
        | _ =>
          simp only [List.any_append, List.any_cons, List.any_nil, Entry.openCall, Bool.or_false] at hany
          exact ih hany hnl
    simp [hph, hnl, hao, hpair]
  · simp [hph, hpair]

theorem mtu_recordAt_of_mem_names {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {incMtu : Nat → Nat → U32} {evMtu : Nat → U32}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)}
    (hreads : MtuHostReads config.receive_bytes key cookieKey incMtu evMtu (toHostLog l) cs)
    (hrows : MtuRowsInv mem laws config key incMtu s cs l)
    {nm : Nat} (hnm : nm ∈ names (toHostLog l)) :
    (recordAt cs (toHostLog l) nm = ⟨[], []⟩) ∨
    (∃ i row, SlotSome mem s i row ∧ slotRecordId i row = nm ∧ row.state = .Listen ∧
      recordAt cs (toHostLog l) nm =
        ⟨[], [⟨boundToAddr row.bound, UInt16.ofNat row.ends.local_port.val, none⟩]⟩) ∨
    (∃ i row, SlotSome mem s i row ∧ slotRecordId i row = nm ∧ HasFourTuple row.state ∧
      recordAt cs (toHostLog l) nm = ⟨[endsToPair row.ends], []⟩) := by
  have hrec := hreads.1 nm hnm
  obtain ⟨c0, rest, hcs_eq, -, -⟩ := hrec.1
  have hne : cs nm ≠ [] := by rw [hcs_eq]; simp
  obtain ⟨inc, hlast⟩ : ∃ inc, (cs nm).getLast? = some inc := ⟨(cs nm).getLast hne, List.getLast?_eq_some_getLast hne⟩
  have hinc_mem : inc ∈ cs nm := List.mem_of_getLast? hlast
  have htot : (subLog nm (toHostLog l)).length = TcpLayerTopHandshakeHostLog.totalOwn (cs nm) := by
    simpa [TcpLayerTopHandshakeHostLog.totalOwn] using congrArg List.length hrec.2.2.2.2.2.1
  have hcur : current (cs nm) (subLog nm (toHostLog l)).length = some (inc, inc.log) := by
    obtain ⟨init, hsp⟩ := List.getLast?_eq_some_iff.mp hlast
    rw [htot, hsp, TcpLayerTopHandshakeHostLog.current_append_right init [inc] (by simp)
      (by rw [TcpLayerTopHandshakeHostLog.totalOwn_append]; omega)]
    have hsub : TcpLayerTopHandshakeHostLog.totalOwn (init ++ [inc]) -
        TcpLayerTopHandshakeHostLog.totalOwn init = inc.own.length := by
      rw [TcpLayerTopHandshakeHostLog.totalOwn_append, TcpLayerTopHandshakeHostLog.totalOwn_cons,
        TcpLayerTopHandshakeHostLog.totalOwn_nil]; omega
    simp [current, hsub, Conn.log]
  by_cases hact : MtuActiveRowOwns incMtu mem laws s cs l nm inc
  · obtain ⟨i, row, hslot, hne_cl, hid, _⟩ := hact
    cases hst : row.state with
    | Closed => exact absurd hst hne_cl
    | Listen => right; left; exact ⟨i, row, hslot, hid, hst, hid ▸ mtu_recordAt_listen hreads hrows hslot hst⟩
    | _ =>
      right; right
      have hft : HasFourTuple row.state := by simp [HasFourTuple, hst]
      exact ⟨i, row, hslot, hid, hft, hid ▸ mtu_recordAt_tcb hreads hrows hslot hft⟩
  · left
    have hend := (hrows.closed_inc_ended nm hnm inc hinc_mem hact).1
    unfold recordAt stateOf; rw [hcur]
    change (if ended inc.proto then _ else _) = _; rw [hend]; rfl

theorem mtu_mem_held_tcbs_iff {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {incMtu : Nat → Nat → U32} {evMtu : Nat → U32}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)}
    (hreads : MtuHostReads config.receive_bytes key cookieKey incMtu evMtu (toHostLog l) cs)
    (hrows : MtuRowsInv mem laws config key incMtu s cs l)
    (p : Lookup.Pair AddressesRoutes.Address) :
    p ∈ (held cs (toHostLog l)).tcbs ↔
      ∃ i row, SlotSome mem s i row ∧ HasFourTuple row.state ∧ endsToPair row.ends = p := by
  simp only [held, List.mem_flatMap]
  constructor
  · rintro ⟨nm, hnm, hp⟩
    rcases mtu_recordAt_of_mem_names hreads hrows hnm with h0 | ⟨_, _, _, _, _, h0⟩ | ⟨i, row, hslot, _, hft, h0⟩
    · rw [h0] at hp; cases hp
    · rw [h0] at hp; cases hp
    · rw [h0] at hp; simp only [List.mem_singleton] at hp; exact ⟨i, row, hslot, hft, hp.symm⟩
  · rintro ⟨i, row, hslot, hft, hpeq⟩
    obtain ⟨_, _, hrm, -⟩ := ((hrows.slot_wf i row hslot).connected hft).matched
    exact ⟨slotRecordId i row, hrm.in_names, by rw [mtu_recordAt_tcb hreads hrows hslot hft, hpeq]; simp⟩

theorem mtu_mem_held_listening_iff {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {incMtu : Nat → Nat → U32} {evMtu : Nat → U32}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)}
    (hreads : MtuHostReads config.receive_bytes key cookieKey incMtu evMtu (toHostLog l) cs)
    (hrows : MtuRowsInv mem laws config key incMtu s cs l)
    (w : Lookup.Awaits AddressesRoutes.Address) :
    w ∈ (held cs (toHostLog l)).listening ↔
      ∃ i row, SlotSome mem s i row ∧ row.state = .Listen ∧
        ⟨boundToAddr row.bound, UInt16.ofNat row.ends.local_port.val, none⟩ = w := by
  simp only [held, List.mem_flatMap]
  constructor
  · rintro ⟨nm, hnm, hw⟩
    rcases mtu_recordAt_of_mem_names hreads hrows hnm with h0 | ⟨i, row, hslot, _, hlis, h0⟩ | ⟨_, _, _, _, _, h0⟩
    · rw [h0] at hw; cases hw
    · rw [h0] at hw; simp only [List.mem_singleton] at hw; exact ⟨i, row, hslot, hlis, hw.symm⟩
    · rw [h0] at hw; cases hw
  · rintro ⟨i, row, hslot, hlis, hweq⟩
    obtain ⟨-, _, -, hrm, -⟩ := (hrows.slot_wf i row hslot).listener hlis
    exact ⟨slotRecordId i row, hrm.in_names, by rw [mtu_recordAt_listen hreads hrows hslot hlis, hweq]; simp⟩


theorem mtu_listen_syn_notBefore_due {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {incMtu0 incMtu' : Nat → Nat → U32}
    {s s2 : Tcp M Bf Rn Rw Ow} {cs0 cs' : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {he : HostEv Msg}
    {at_ : Usize} {finalRow : conn.Conn Bf Rn} {inc' : Inc Msg} {rx : Rx}
    (hnb : MtuNotBeforeInv incMtu0 mem laws s cs0 l)
    (hdue : MtuDueInv incMtu0 mem laws s cs0 l)
    (hact_cases : ∀ j rj c0, MtuActiveRowInc incMtu' mem laws s2 cs' (l ++ [.host he]) j rj c0 →
      (at_ = j ∧ finalRow = rj ∧ inc' = c0) ∨ (j ≠ at_ ∧ MtuActiveRowInc incMtu0 mem laws s cs0 l j rj c0))
    (hslot2_cases : ∀ j rj, SlotSome mem s2 j rj ↔
      (at_ = j ∧ finalRow = rj) ∨ (j ≠ at_ ∧ SlotSome mem s j rj))
    (hr'_st : finalRow.state = .SynReceived)
    (hnb_row' : AcceptedSynTimers finalRow)
    (hr'_owes : finalRow.owes = true)
    (hr'_rst : finalRow.reset = conn.Reset.None)
    (hnoPending : NoPendingEndpointObligations tcpEndpointConfig inc'.agreed
      (entries inc'.log) inc'.start.isReopened (inc'.own.any Ev.isRebuilt))
    (hproto' : inc'.proto = [.received rx])
    (noAck : needsAck inc'.agreed [] rx = false)
    (hclk_le : s.clock.val ≤ s2.clock.val)
    (hrep_eq : s2.reports_owed = s.reports_owed)
    (hflight : finalRow.send.una = finalRow.send.max) :
    MtuNotBeforeInv incMtu' mem laws s2 cs' (l ++ [.host he]) ∧
    MtuDueInv incMtu' mem laws s2 cs' (l ++ [.host he]) := by
  have hno_tw : finalRow.state ≠ .TimeWait := by rw [hr'_st]; simp
  obtain ⟨htr, htp, httw, hta, hti, hkaa, huta, hkow, htwf, -, hkad, hutd, hrttm, hrttc, hwake⟩ := hnb_row'
  refine ⟨?_, ?_⟩
  · exact
      { rto_floor := fun j rj c0 ha hrt => by
          rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
          · exact False.elim (hrt htr)
          · exact hnb.rto_floor j rj c0 ha0 hrt
        persist_floor := fun j rj c0 ha hpt => by
          rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
          · exact False.elim (hpt htp)
          · exact hnb.persist_floor j rj c0 ha0 hpt
        persist_at_una := fun j rj c0 ha hpt => by
          rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
          · exact False.elim (hpt htp)
          · exact (hnb.persist_at_una j rj c0 ha0).clock_mono hclk_le hpt
        time_wait_exact := fun j rj c0 ha htw => by
          rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
          · exact False.elim (hno_tw htw)
          · exact hnb.time_wait_exact j rj c0 ha0 htw
        time_wait_only := fun j rj hsj hne => by
          rcases (hslot2_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hs_old⟩
          · exact ⟨httw, htwf⟩
          · exact hnb.time_wait_only j rj hs_old hne
        user_timeout_valid := fun j rj hsj hut => by
          rcases (hslot2_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hs_old⟩
          · exact False.elim (hut huta)
          · exact hnb.user_timeout_valid j rj hs_old hut
        idle_positive_and_eligible := fun j rj hsj hid => by
          rcases (hslot2_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hs_old⟩
          · exact False.elim (hid hti)
          · exact hnb.idle_positive_and_eligible j rj hs_old hid
        idle_deadlines_exact := fun j rj hsj => by
          rcases (hslot2_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hs_old⟩
          · exact ⟨by simp [hti, hkaa, huta], fun _ => hkow, fun _ => ⟨hkaa, huta, hkow⟩,
              fun _ => ⟨by rw [hkad, hkaa], by rw [hutd, huta]⟩,
              KaOwedDue.of_no hkow⟩
          · exact hnb.idle_deadlines_exact j rj hs_old
        rtt_min_floor := fun j rj hsj => by
          rcases (hslot2_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hs_old⟩
          · exact ⟨hrttm, hrttc⟩
          · exact hnb.rtt_min_floor j rj hs_old
        timers_wake_eq := fun j rj hsj => by
          rcases (hslot2_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hs_old⟩
          · simp [hwake, htr, hta, httw, htp, hti]
          · exact hnb.timers_wake_eq j rj hs_old }
  · exact
      { owed_conn_replies := fun j rj c0 ha hne => by
          rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
          · exact Or.inl (Or.inl hr'_owes)
          · exact owedHeld_mono (hdue.owed_conn_replies j rj c0 ha0 hne) hclk_le
        active_open_syn_due := fun j rj c0 ha hss hnx => by
          rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
          · rw [hr'_st] at hss; cases hss
          · exact (hdue.active_open_syn_due j rj c0 ha0 hss hnx).imp id
              (fun h2 => ⟨h2.1, h2.2.imp id (fun h3 => by omega)⟩)
        fin_queued_ready := fun j rj c0 ha hq => by
          rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
          · exact fun _ _ _ => .inl (Or.inl hr'_owes)
          · exact hdue.fin_queued_ready j rj c0 ha0 hq
        ack_deadline_armed := fun j rj c0 idx rx0 ha hidx hna hno => by
          rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
          · rw [hproto'] at hidx hna
            cases idx with
            | zero =>
              simp only [List.getElem?_cons_zero, Option.some.injEq, Event.received.injEq] at hidx
              subst hidx; simp only [List.take_zero] at hna; rw [noAck] at hna; cases hna
            | succ k => simp at hidx
          · obtain ⟨a1, a2, a3, hdisj⟩ := hdue.ack_deadline_armed j rj c0 idx rx0 ha0 hidx hna hno
            refine ⟨a1, a2, a3, ?_⟩
            rcases hdisj with d1 | ⟨d2a, d2b, hdef⟩ | d3
            · exact Or.inl d1
            · exact Or.inr (Or.inl ⟨d2a, d2b,
                hdef.imp TcpLayerTopHandshakeStatusSet.ackDeferredBelow_append_left (fun _ => by omega)⟩)
            · exact Or.inr (Or.inr d3)
        unacked_rto_armed := fun j rj c0 t0 ha heo => by
          rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
          · simp [earliestOutstanding, hproto', sndState, SndState.init, withPrefix, withPrefixAux, sndStep] at heo
          · obtain ⟨hlt, hdisj⟩ := hdue.unacked_rto_armed j rj c0 t0 ha0 heo
            refine ⟨hlt, ?_⟩
            rcases hdisj with d1 | d2 | d3
            · exact Or.inl d1
            · exact Or.inr (Or.inl d2)
            · exact Or.inr (Or.inr (d3.clock_mono hclk_le))
        unacked_retransmit_armed := fun j rj c0 ha hlt => by
          rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
          · rw [hflight] at hlt; exact False.elim (Nat.lt_irrefl _ hlt)
          · rcases hdue.unacked_retransmit_armed j rj c0 ha0 hlt with d1 | d2 | d3
            · exact Or.inl d1
            · exact Or.inr (Or.inl (d2.clock_mono hclk_le))
            · exact Or.inr (Or.inr d3)
        zwp_armed := fun j rj c0 b ha hpw hlen => by
          rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
          · exact ⟨fun _ => Or.inl (Or.inl hr'_owes), fun _ => Or.inl (Or.inl hr'_owes)⟩
          · obtain ⟨h1, h2⟩ := hdue.zwp_armed j rj c0 b ha0 hpw hlen
            refine ⟨fun heq => ?_, fun hlt => ?_⟩
            · rcases h1 heq with d1 | d2 | hrt_zwp | d3
              · exact Or.inl d1
              · exact Or.inr (Or.inl d2)
              · exact Or.inr (Or.inr (Or.inl hrt_zwp))
              · exact Or.inr (Or.inr (Or.inr (d3.clock_mono hclk_le)))
            · rcases h2 hlt with d1 | d2 | d3
              · exact Or.inl d1
              · exact Or.inr (Or.inl d2)
              · exact Or.inr (Or.inr (d3.clock_mono hclk_le))
        fin_queued_progress := fun j rj c0 ha hq => by
          rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
          · exact Or.inl (Or.inl hr'_owes)
          · rcases hdue.fin_queued_progress j rj c0 ha0 hq with d1 | d2 | d3 | d4
            · exact Or.inl d1
            · exact Or.inr (Or.inl d2)
            · exact Or.inr (Or.inr (Or.inl d3))
            · exact Or.inr (Or.inr (Or.inr (by omega)))
        unsent_progress := fun j rj c0 ha hft hns hpos0 hum => by
          rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
          · exact Or.inl (Or.inl hr'_owes)
          · rcases hdue.unsent_progress j rj c0 ha0 hft hns hpos0 hum with d1 | d2 | d3
            · exact Or.inl d1
            · exact Or.inr (Or.inl d2)
            · exact Or.inr (Or.inr (by omega))
        pending_reset_tracked := fun j rj hsj hnr => by
          rcases (hslot2_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hs_old⟩
          · exact False.elim (hnr hr'_rst)
          · exact hdue.pending_reset_tracked j rj hs_old hnr
        pending_report_pullable := fun j rj c0 ha hnp => by
          rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
          · exact False.elim (hnp hnoPending)
          · rw [hrep_eq]; exact hdue.pending_report_pullable j rj c0 ha0 hnp }

theorem mtu_inc_start_fresh_or_listen {receiveBytes : Usize} {key : Std.Array U8 32#usize}
    {incMtuAt : Nat → U32} {sub : List (Tagged Msg)} {init : List (Inc Msg)} {inc : Inc Msg}
    {staleOffer : Inc Msg → Nat → List (Option Bool)} {handedOff : Inc Msg → Bool}
    (hrec : MtuRecReads receiveBytes key incMtuAt sub (init ++ [inc]) staleOffer handedOff)
    (hpr : inc.proto = []) : inc.start = .fresh ∨ inc.start = .listen := by
  have hfirst := hrec.1
  cases init with
  | nil =>
    obtain ⟨_, _, hc, hst, _⟩ := hfirst
    simp only [List.nil_append, List.cons.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    exact Or.inl hst
  | cons d rest =>
    have hlk := hrec.2.1
    have hns : inc.start = .fresh ∨ inc.start = .listen ∨ inc.start = .reopened ∨ ∃ x, inc.start = .resumed x := by
      cases inc.start <;> simp
    rcases hns with h1 | h1 | h1 | ⟨_, h1⟩
    · exact Or.inl h1
    · exact Or.inr h1
    · exfalso
      have haux : ∀ (b : Option (Conn Msg)) (L : List (Inc Msg)),
          TcpProtoSpec.Linked b (L.map Inc.toConn) →
          ∀ a, L.getLast? = some a → L.length ≥ 2 →
            ∃ prev, TcpProtoSpec.Follows none prev a.toConn ∨ ∃ p0, TcpProtoSpec.Follows (some p0) prev a.toConn := by
        intro b L; induction L generalizing b with
        | nil => intro _ _ hl; simp at hl
        | cons u vs ih =>
          intro hlk' a hlast' hlen
          cases vs with
          | nil => simp at hlen
          | cons v ws =>
            cases ws with
            | nil =>
              simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hlast'
              subst hlast'; cases b with
              | none => exact ⟨u.toConn, Or.inl hlk'.1⟩
              | some p0 => exact ⟨u.toConn, Or.inr ⟨p0, hlk'.1⟩⟩
            | cons w zs => exact ih (some u.toConn) hlk'.2 a (by simpa using hlast') (by simp)
      obtain ⟨prev, hprev | ⟨_, hprev⟩⟩ := haux none (d :: rest ++ [inc]) hlk inc
        (show ((d :: rest) ++ [inc]).getLast? = some inc from List.getLast?_concat) (by simp)
      · have := hprev.2.2; rw [h1] at this; obtain ⟨_, _, _, _, _, hcb⟩ := this
        have hne : inc.proto ≠ [] := by
          rw [Conn.proto_eq, Conn.log_eq, hcb, HostCalls.Uniq.entries_append, HostCalls.Uniq.proj_append,
            reopenCarried_proj]; simp
        exact hne hpr
      · have := hprev.2.2; rw [h1] at this; obtain ⟨_, _, _, _, _, hcb⟩ := this
        have hne : inc.proto ≠ [] := by
          rw [Conn.proto_eq, Conn.log_eq, hcb, HostCalls.Uniq.entries_append, HostCalls.Uniq.proj_append,
            reopenCarried_proj]; simp
        exact hne hpr
    · exfalso
      have haux : ∀ (b : Option (Conn Msg)) (L : List (Inc Msg)),
          TcpProtoSpec.Linked b (L.map Inc.toConn) →
          ∀ (a : Inc Msg) (b0 : Bool), L.getLast? = some a → L.length ≥ 2 → a.start = .resumed b0 → False := by
        intro b L; induction L generalizing b with
        | nil => intro _ _ _ hl; simp at hl
        | cons u vs ih =>
          intro hlk' a b0 hlast' hlen hres
          cases vs with
          | nil => simp at hlen
          | cons v ws =>
            cases ws with
            | nil =>
              simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hlast'
              subst hlast'; have hf := hlk'.1.2.2; rw [hres] at hf; exact hf.elim
            | cons w zs => exact ih (some u.toConn) hlk'.2 a b0 (by simpa using hlast') (by simp) hres
      exact haux none (d :: rest ++ [inc]) hlk inc _
        (show ((d :: rest) ++ [inc]).getLast? = some inc from List.getLast?_concat) (by simp) h1

/-- A clean `Listen` incarnation whose log still listens binds its own pair's
local address to `boundToAddr bound` whenever `boundToAddr bound = some a`. -/
theorem mtu_listen_inc_local_bound {receiveBytes : Usize} {key : Std.Array U8 32#usize}
    {oldMtu : U32} {bound : conn.Bound} {inc : Inc Msg}
    {staleOffer : Nat → List (Option Bool)} {handedOff : Bool}
    (hok : Inc.Ok (tcpLocalConfigOf receiveBytes oldMtu) key 0 tcpEndpointConfig inc staleOffer handedOff)
    (hnotReop : inc.start.isReopened = false)
    (hlis_log : listens inc.log = true)
    (hent_ok : ∀ e ∈ entries inc.log, ListenEntryOk bound e) :
    ∀ net0, network inc.pair = some net0 →
      ∀ a, boundToAddr bound = some a → net0.localAddress = a := by
  intro net0 hnet0 a ha
  obtain ⟨net1, hnet1, _, htr1⟩ := hok
  rw [hnet0] at hnet1; obtain rfl := Option.some.inj hnet1
  rw [hnotReop] at htr1
  unfold listens lastCall at hlis_log
  simp only [beq_iff_eq] at hlis_log
  obtain ⟨_, hfm⟩ := List.head?_eq_some_iff.mp hlis_log
  obtain ⟨e, he_rev, he_eq⟩ := List.mem_filterMap.mp (hfm ▸ List.mem_cons_self)
  cases e with
  | user t0 c =>
    cases c with
    | openPassive la =>
      obtain ⟨i, hi, heq⟩ := List.getElem_of_mem (List.mem_reverse.mp he_rev)
      have hi' : (entries inc.log)[i]? = some (.user t0 (.openPassive la)) := by
        rw [List.getElem?_eq_getElem hi, heq]
      have hla : la = some a := (hent_ok _ (List.mem_of_getElem? hi')).trans ha
      rw [hla] at hi'
      exact (((htr1.open_ok).1 i t0 (.openPassive (some a)) hi').1 a (Or.inr rfl)).1
    | openActive _ _ _ => simp at he_eq
    | _ => simp at he_eq
  | _ => simp at he_eq

end ListenSynHelpers

end StackGlue.Poll
