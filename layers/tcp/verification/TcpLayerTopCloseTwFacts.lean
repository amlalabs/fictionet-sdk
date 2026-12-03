import TcpLayerTopCloseTwStay
import TcpLayerTopCloseArrivalInputs
import TcpLayerTopTimersEmitSent
import TcpLayerTopHandshakeConnOps
import TcpLayerTopHandshakeStatusSetRowStep
import TcpLayerTopTimersRtoSpecs
import TcpLayerTopChallengeCount
import TcpLayerTopRowReads

/-! # Standalone TIME-WAIT and idle/ECN row invariants (`TcpLayerTopCloseTwFacts`)

Carries the per-row invariants required by `TcpLayerTopCloseTwStay.TwRowFacts`
next to `TcpLayerTopInv` (without modifying `TcpLayerTopInv` or any Rust code):

* `keep_alive_off_probes` (on `HasFourTuple` states) and `tw_probes` (on
  `TimeWait`): keep-alives disabled (`keep_alive_ms = seq.FAR`) or `TimeWait`
  implies `probes_unanswered = 0#u8`. `RowsInv.slot_wf` gives
  `idle = Off → keep_alive_ms = FAR`, yielding `TwRowFacts.idle_off_probes`;
  tracking `tw_probes` ensures `reopen.saved` preserves it across `restore_time_wait`.
  Gating `keep_alive_off_probes` on `HasFourTuple` cleanly accommodates `Abort`
  (`close_row`) followed by `open_passive` (`reset_settings`), because both
  `open_active` and `accept_syn` call `start_sending` → `start_idle`, which
  resets `probes_unanswered = 0#u8` upon entering a four-tuple state.
* `ecn_off_quiet`: a live four-tuple row with `agreed.ecn = Off` has
  `ecn.ece_owed = false` (likewise preserved across `reopen.saved` and
  `restore_time_wait`).
* `reopen_from_tw_state`: `reopen.from_tw = true → state = SynReceived`.

Provides base-case (`Tcp.new`), frame, slot-update, `apply_setting`, `heard`,
`idle_sent`, `enter_time_wait`, `arrive_ecn`, `close_row`, `listen_again`,
`open_active`, `open_passive`, `accept_syn`, `reopen_from_time_wait`, and
`restore_time_wait` producers (against the two-field `early.dropped` /
`sacked.dropped` run-clear markers and `offer_syn_window`), plus direct
consumer bridges from both `HostTwFacts` and `TcpLayerTopRowReads.RowReads`
into `TcpLayerTopCloseTwStay.TwRowFacts` and `CloseArrivalLeaves.time_wait_challenge`
(via `TcpLayerTopChallengeCount`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopStart
open TcpLayerTopCloseTwStay TcpLayerTopCloseArrivalRoute
open TcpLayerTopCloseSpec TcpLayerTopCloseArriveSpec
open TcpLayerTopHandshakeRowSpecs TcpLayerTopHandshakeStatusSet
open TcpLayerTopHandshakeConnSpecs TcpLayerTopHandshakeConnOps
open TcpLayerTopTimersEmitSent TcpLayerTopTimersTickRto
open TcpLayerTopDataRfcRx (challengeCountSince)
open TcpLayerTopRowReads (RowReads)

set_option autoImplicit false

namespace TcpLayerTopCloseTwFacts

open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)

/-- Per-row idle-probe and ECN-echo invariants of a single connection slot,
carried alongside `RowMatchesInc` and `SavedTw`. -/
structure RowTwFacts {Bf Rn : Type} (row : conn.Conn Bf Rn) : Prop where
  /-- Keep-alive disabled on a live four-tuple row means zero unanswered keep-alive probes. -/
  keep_alive_off_probes : HasFourTuple row.state → row.keep_alive_ms = seq.FAR →
    row.probes_unanswered = 0#u8
  /-- A TIME-WAIT row has zero unanswered keep-alive probes. -/
  tw_probes : row.state = .TimeWait → row.probes_unanswered = 0#u8
  /-- A four-tuple row without agreed ECN owes no ECN-Echo. -/
  ecn_off_quiet : HasFourTuple row.state → row.agreed.ecn = conn.Ecn.Off →
    row.ecn.ece_owed = false
  /-- Only a `SynReceived` row can hold `reopen.from_tw = true`. -/
  reopen_from_tw_state : row.reopen.from_tw = true → row.state = .SynReceived
  /-- A TIME-WAIT reopen saves a TIME-WAIT incarnation with zero unanswered probes
  and quiet ECN-Echo when ECN was not agreed. -/
  saved_tw : row.reopen.from_tw = true → ∀ sv, row.reopen.saved = some sv →
    sv.probes_unanswered = 0#u8 ∧ (sv.agreed.ecn = conn.Ecn.Off → sv.ecn.ece_owed = false)

/-- Host-level invariant: every present slot satisfies `RowTwFacts`. -/
def HostTwFacts {M Bf Rn Rw Ow Ls : Type} (mem : memory.Memory M Bf Rn Rw Ow Ls)
    (s : Tcp M Bf Rn Rw Ow Ls) : Prop :=
  ∀ i row, SlotSome mem s i row → RowTwFacts row

/-! ## Consumer bridges -/

/-- Derive `idle = Off → probes_unanswered = 0#u8` on a four-tuple row from
`keep_alive_off_probes` and `RowsInv.slot_wf`'s idle/setting equivalence. -/
theorem RowTwFacts.idle_off_probes_of_iff {Bf Rn : Type} {row : conn.Conn Bf Rn}
    (facts : RowTwFacts row) (four : HasFourTuple row.state)
    (idle_iff : row.idle = conn.Idle.Off ↔
      (row.keep_alive_ms = seq.FAR ∧ row.user_timeout_ms = seq.FAR)) :
    row.idle = conn.Idle.Off → row.probes_unanswered = 0#u8 :=
  fun off => facts.keep_alive_off_probes four (idle_iff.mp off).1

/-- Build `TcpLayerTopCloseTwStay.TwRowFacts` directly from `HostTwFacts` on the
selected TIME-WAIT row. -/
theorem twRowFacts_of_hostTwFacts {M Bf Rn Rw Ow Ls : Type}
    {mem : memory.Memory M Bf Rn Rw Ow Ls} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow Ls} {l : List (CallsEv Msg)} {b : Bl}
    (host : HostTwFacts mem s) :
    TwRowFacts mem laws config key s l b where
  idle_off_probes := fun i row _ selected state _ => by
    obtain ⟨_, _, _, _, _, _, slot, _, _, _⟩ := selected.active
    exact (host i row slot).tw_probes state
  ecn_off_quiet := fun i row _ selected state off => by
    obtain ⟨_, _, _, _, _, _, slot, _, _, _⟩ := selected.active
    exact (host i row slot).ecn_off_quiet (by rw [state]; trivial) off

/-- Build `TcpLayerTopCloseTwStay.TwRowFacts` directly from `RowReads` on the
selected TIME-WAIT row. -/
theorem twRowFacts_of_rowReads {M Bf Rn Rw Ow Ls : Type}
    {mem : memory.Memory M Bf Rn Rw Ow Ls} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow Ls} {l : List (CallsEv Msg)} {b : Bl}
    (reads : ∀ i row cs inc, ActiveRowInc mem laws s cs l i row inc → RowReads row inc) :
    TwRowFacts mem laws config key s l b where
  idle_off_probes := fun i row _ selected state _ => by
    obtain ⟨cs, inc, _, _, _, _, active⟩ := selected.active
    exact (reads i row cs inc active).tw_probes_zero state
  ecn_off_quiet := fun i row _ selected state off => by
    obtain ⟨cs, inc, _, _, _, _, active⟩ := selected.active
    exact (reads i row cs inc active).ecn_off_quiet (by rw [state]; trivial) off

/-- Build `CloseArrivalLeaves.time_wait_challenge` on the selected TIME-WAIT row
using `RowReads.challenge_sync` (`TcpLayerTopChallengeCount`) and `RowMatchesInc`. -/
theorem time_wait_challenge_of_rowReads {M Bf Rn Rw Ow Ls : Type}
    {mem : memory.Memory M Bf Rn Rw Ow Ls} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow Ls} {l : List (CallsEv Msg)} {b : Bl}
    (reads : ∀ i row cs inc, ActiveRowInc mem laws s cs l i row inc → RowReads row inc) :
    ∀ i row hasFin, SelectedCloseArrival mem laws config key s l b i row hasFin →
      row.state = .TimeWait → ∀ cs inc, ActiveRowInc mem laws s cs l i row inc →
        row.settings.challenge_limit.val = challengeLimitNow tcpEndpointConfig (entries inc.log) ∧
        row.settings.challenge_interval_ms.val = challengeIntervalNow tcpEndpointConfig (entries inc.log) ∧
        row.incarnation.challenge.count.val ≤ challengeCountSince
          (tcpLocalConfigOf config.receive_bytes key) inc.agreed (entries inc.log)
          row.incarnation.challenge.window_ms.val := by
  intro i row _ _ state cs inc active
  have four : HasFourTuple row.state := by rw [state]; trivial
  exact ⟨active.2.2.2.settings_reads.2.1, active.2.2.2.settings_reads.2.2,
    ((reads i row cs inc active).challenge_sync four).2 config.receive_bytes key⟩

/-! ## Base case (`Tcp.new`) and slot-level framing -/

/-- `conn.Conn.reset_closed_in_place` clears both run slices with explicit two-field
markers (`len := 0#usize, dropped := 0#u64`) and produces a clean closed row
satisfying `RowTwFacts`. -/
theorem reset_closed_in_place_twFacts {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run))
    (row row' : conn.Conn B E)
    (h : conn.Conn.reset_closed_in_place bR bM eR eM row = ok row') :
    RowTwFacts row' := by
  unfold conn.Conn.reset_closed_in_place at h
  obtain ⟨incarnation, incarnationRun, h⟩ := bind_ok_inv h
  obtain ⟨_, sendRun, h⟩ := bind_ok_inv h
  obtain ⟨_, receiveRun, h⟩ := bind_ok_inv h
  obtain ⟨_, earlyRun, h⟩ := bind_ok_inv h
  obtain ⟨_, sackRun, h⟩ := bind_ok_inv h
  obtain rfl := ok_inj h
  unfold conn.Incarnation.EMPTY at incarnationRun
  obtain ⟨_, _, incarnationRun⟩ := bind_ok_inv incarnationRun
  obtain ⟨_, _, incarnationRun⟩ := bind_ok_inv incarnationRun
  obtain rfl := ok_inj incarnationRun
  unfold ring.Ring.clear at sendRun receiveRun
  unfold assemble.Runs.clear at earlyRun sackRun
  obtain rfl := ok_inj sendRun
  obtain rfl := ok_inj receiveRun
  obtain rfl := ok_inj earlyRun
  obtain rfl := ok_inj sackRun
  refine
    { keep_alive_off_probes := fun hft => False.elim hft
      tw_probes := fun htw => by cases htw
      ecn_off_quiet := fun hft => False.elim hft
      reopen_from_tw_state := fun hftw => by simp [conn.ReopenState.NONE] at hftw
      saved_tw := fun hftw => by simp [conn.ReopenState.NONE] at hftw }

/-- Exact two-field run-clear readback (`len := 0#usize, dropped := 0#u64`) for
`conn.Conn.reset_closed_in_place`. -/
theorem reset_closed_in_place_runs_cleared {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run))
    (row row' : conn.Conn B E)
    (h : conn.Conn.reset_closed_in_place bR bM eR eM row = ok row') :
    row'.early = { row.early with len := 0#usize, dropped := 0#u64 } ∧
    row'.sacked = { row.sacked with len := 0#usize, dropped := 0#u64 } := by
  unfold conn.Conn.reset_closed_in_place at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, earlyRun, h⟩ := bind_ok_inv h
  obtain ⟨_, sackRun, h⟩ := bind_ok_inv h
  obtain rfl := ok_inj h
  unfold assemble.Runs.clear at earlyRun sackRun
  obtain rfl := ok_inj earlyRun
  obtain rfl := ok_inj sackRun
  exact ⟨rfl, rfl⟩

/-- `Tcp.new` establishes `HostTwFacts` on every present slot of the initial host. -/
theorem hostTwFacts_of_tcp_new {M Bf Rn Rw Ow Ls : Type}
    (mem : memory.Memory M Bf Rn Rw Ow Ls) (laws : TcpStorageLaws mem)
    (config : memory.Config) (arenas : memory.Arenas M Bf Rn Rw Ow Ls)
    (key : Array U8 32#usize) (s₀ : Tcp M Bf Rn Rw Ow Ls)
    (start : Tcp.new mem config arenas key = ok (some s₀)) :
    HostTwFacts mem s₀ := by
  unfold Tcp.new at start
  obtain ⟨_, _, start⟩ := bind_ok_inv start
  split at start
  · cases ok_inj start
  · obtain ⟨_, _, start⟩ := bind_ok_inv start
    obtain ⟨cnt, hcnt, start⟩ := bind_ok_inv start
    split at start
    · cases ok_inj start
    · obtain ⟨_, _, start⟩ := bind_ok_inv start
      dsimp only at start
      split at start
      · cases ok_inj start
      · obtain ⟨_, _, start⟩ := bind_ok_inv start
        split at start
        · obtain ⟨rows', hreset, start⟩ := bind_ok_inv start
          obtain rfl := Option.some.inj (ok_inj start)
          obtain ⟨hcnt', hreset_all⟩ := reset_rows_spec laws.rows hcnt hreset
          intro i row ⟨n, hn, hi, hrow⟩
          rw [hcnt'] at hn
          obtain rfl := ok_inj hn
          obtain ⟨_, _, hres⟩ := hreset_all i hi row hrow
          exact reset_closed_in_place_twFacts _ _ _ _ _ row hres
        · cases ok_inj start

/-- Frame preservation: any step keeping the read fields keeps `RowTwFacts`. -/
theorem RowTwFacts.of_unchanged {Bf Rn : Type} {row row' : conn.Conn Bf Rn}
    (facts : RowTwFacts row)
    (ka : row'.keep_alive_ms = row.keep_alive_ms)
    (probes : row'.probes_unanswered = row.probes_unanswered)
    (state : row'.state = row.state)
    (agreedEcn : row'.agreed.ecn = row.agreed.ecn)
    (ece : row'.ecn.ece_owed = row.ecn.ece_owed)
    (reopen : row'.reopen = row.reopen) :
    RowTwFacts row' where
  keep_alive_off_probes := fun hft h => by
    rw [probes]; exact facts.keep_alive_off_probes (state ▸ hft) (ka ▸ h)
  tw_probes := fun h => by
    rw [probes]; exact facts.tw_probes (state ▸ h)
  ecn_off_quiet := fun hft h => by
    rw [ece]; exact facts.ecn_off_quiet (state ▸ hft) (agreedEcn ▸ h)
  reopen_from_tw_state := fun hftw => by
    rw [state]; exact facts.reopen_from_tw_state (reopen ▸ hftw)
  saved_tw := fun hftw sv hsv =>
    facts.saved_tw (reopen ▸ hftw) sv (reopen ▸ hsv)

/-- Updating a single slot `i` to a row satisfying `RowTwFacts` preserves `HostTwFacts`. -/
theorem HostTwFacts.of_slotUpdate {M Bf Rn Rw Ow Ls : Type}
    {mem : memory.Memory M Bf Rn Rw Ow Ls}
    {s s' : Tcp M Bf Rn Rw Ow Ls} {i : Usize} {row' : conn.Conn Bf Rn}
    (host : HostTwFacts mem s)
    (up : TcpLayerTopTimersTickFrame.SlotUpdate mem s s' i row')
    (facts' : RowTwFacts row') :
    HostTwFacts mem s' := by
  intro j row ⟨n, hcnt, hj, hrow⟩
  by_cases heq : j = i
  · subst heq
    rw [up.at_row] at hrow
    obtain rfl := Option.some.inj (ok_inj hrow)
    exact facts'
  · have hother := up.other j heq
    rw [hother] at hrow
    exact host j row ⟨n, up.count.symm.trans hcnt, hj, hrow⟩

/-! ## Native step producers -/

/-- Setting `KeepAliveMs seq.FAR` clears `probes_unanswered` to `0#u8`. -/
theorem apply_setting_keepAlive_far_probes {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run))
    {c c' : conn.Conn B E}
    (h : conn.Conn.apply_setting bR bM eR eM c (.KeepAliveMs seq.FAR) = ok c') :
    c'.probes_unanswered = 0#u8 := by
  unfold conn.Conn.apply_setting at h
  dsimp only at h
  unfold alive.Conn.set_keep_alive at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
  have hi1_p : i1.probes_unanswered = 0#u8 := by
    split at hi1
    · obtain rfl := ok_inj hi1; rfl
    · simp only [↓reduceIte] at hi1
      obtain rfl := ok_inj hi1; rfl
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  rw [settle_idle_spec, bind_ok] at h
  obtain ⟨_, _, _, _, harm, _⟩ := arm_idle_spec bR bM eR eM _
  rw [harm] at h
  obtain rfl := ok_inj h
  exact hi1_p

/-- `conn.Conn.apply_setting` preserves `RowTwFacts`. -/
theorem RowTwFacts.of_apply_setting_wf {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {c c' : conn.Conn B E} {setting : fictionet_interface_streams.tcp.TcpSetting}
    (facts : RowTwFacts c)
    (hset : conn.Conn.apply_setting bR bM eR eM c setting = ok c')
    (wf : SettingWf c c' setting) :
    RowTwFacts c' := by
  refine
    { keep_alive_off_probes := fun hft hka => ?_
      tw_probes := fun htw => by
        have h0 := facts.tw_probes (wf.preserves.state ▸ htw)
        have hle := wf.probes_le
        rw [h0] at hle
        exact UScalar.eq_of_val_eq (Nat.le_zero.mp hle)
      ecn_off_quiet := fun hft hoff => by
        rw [wf.ecn_ece]
        exact facts.ecn_off_quiet (wf.preserves.state ▸ hft) (wf.preserves.agreed ▸ hoff)
      reopen_from_tw_state := fun hftw => by
        rw [wf.preserves.state]
        exact facts.reopen_from_tw_state (wf.preserves.reopen ▸ hftw)
      saved_tw := fun hftw sv hsv =>
        facts.saved_tw (wf.preserves.reopen ▸ hftw) sv (wf.preserves.reopen ▸ hsv) }
  cases setting with
  | KeepAliveMs ms =>
    have hms : ms = seq.FAR := (wf.ka_ms_set ms rfl).1.mp hka
    subst hms
    exact apply_setting_keepAlive_far_probes bR bM eR eM hset
  | _ =>
    have hka0 : c.keep_alive_ms = seq.FAR := by
      rw [← wf.ka_ms_other (fun _ h => by cases h)]
      exact hka
    have h0 := facts.keep_alive_off_probes (wf.preserves.state ▸ hft) hka0
    have hle := wf.probes_le
    rw [h0] at hle
    exact UScalar.eq_of_val_eq (Nat.le_zero.mp hle)

/-- `alive.Conn.heard` on a four-tuple row preserves `RowTwFacts` and clears
`probes_unanswered` to `0#u8` unconditionally. -/
theorem RowTwFacts.of_heard {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {c c' : conn.Conn B E} {now : U64}
    (facts : RowTwFacts c) (four : HasFourTuple c.state)
    (idle_iff : c.idle = conn.Idle.Off ↔
      (c.keep_alive_ms = seq.FAR ∧ c.user_timeout_ms = seq.FAR))
    (h : alive.Conn.heard bR bM eR eM c now = ok c') :
    RowTwFacts c' ∧ c'.probes_unanswered = 0#u8 := by
  unfold alive.Conn.heard alive.Conn.idle_on at h
  cases hidle : c.incarnation.idle with
  | Off =>
    simp only [hidle, bind_ok, Bool.false_eq_true, ↓reduceIte] at h
    obtain rfl := ok_inj h
    exact ⟨facts, facts.idle_off_probes_of_iff four idle_iff hidle⟩
  | On =>
    simp only [hidle, bind_ok, ↓reduceIte] at h
    obtain ⟨_, _, _, _, harm, _⟩ := arm_idle_spec bR bM eR eM _
    rw [harm] at h
    obtain rfl := ok_inj h
    refine ⟨?_, rfl⟩
    exact
      { keep_alive_off_probes := fun _ _ => rfl
        tw_probes := fun _ => rfl
        ecn_off_quiet := fun hft => facts.ecn_off_quiet hft
        reopen_from_tw_state := facts.reopen_from_tw_state
        saved_tw := facts.saved_tw }

/-- `alive.Conn.idle_sent` preserves `RowTwFacts` when keep-alive probes are not
sent with `keep_alive_ms = FAR` or in `TimeWait`. -/
theorem RowTwFacts.of_idle_sent {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {c c' : conn.Conn B E} {plan : output.Plan} {now : U64}
    (facts : RowTwFacts c)
    (notKa : (c.keep_alive_ms = seq.FAR ∨ c.state = .TimeWait) →
      ¬ (plan.seq.val < c.incarnation.send.next.val ∧ plan.text = 0#u64 ∧
         (plan.flags &&& arrive.FIN) = 0#u8))
    (h : alive.Conn.idle_sent bR bM eR eM c plan now = ok c') :
    RowTwFacts c' := by
  have hs := idle_sent_spec bR bM eR eM c plan now
  rw [hs] at h
  obtain rfl := ok_inj h
  refine
    { keep_alive_off_probes := fun hft hka => ?_
      tw_probes := fun htw => ?_
      ecn_off_quiet := facts.ecn_off_quiet
      reopen_from_tw_state := facts.reopen_from_tw_state
      saved_tw := facts.saved_tw }
  · have hfal : decide (plan.seq.val < c.incarnation.send.next.val ∧ plan.text = 0#u64 ∧
        (plan.flags &&& arrive.FIN) = 0#u8) = false :=
      decide_eq_false (notKa (Or.inl hka))
    simpa [hfal] using facts.keep_alive_off_probes hft hka
  · have hfal : decide (plan.seq.val < c.incarnation.send.next.val ∧ plan.text = 0#u64 ∧
        (plan.flags &&& arrive.FIN) = 0#u8) = false :=
      decide_eq_false (notKa (Or.inr htw))
    simpa [hfal] using facts.tw_probes htw

/-- `conn.Conn.enter_time_wait` preserves `RowTwFacts` once `probes_unanswered = 0#u8`
(established by `heard` on every accepted arrival) and `reopen.from_tw = false`. -/
theorem RowTwFacts.of_enter_time_wait {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {c c' : conn.Conn B E} {now : U64}
    (facts : RowTwFacts c) (four : HasFourTuple c.state)
    (probes0 : c.probes_unanswered = 0#u8) (notTw : c.reopen.from_tw = false)
    (h : conn.Conn.enter_time_wait bR bM eR eM c now = ok c') :
    RowTwFacts c' := by
  obtain ⟨_, run, _⟩ := enter_time_wait_spec bR bM eR eM c now
  rw [run] at h
  obtain rfl := ok_inj h
  exact
    { keep_alive_off_probes := fun _ _ => probes0
      tw_probes := fun _ => probes0
      ecn_off_quiet := fun _ => facts.ecn_off_quiet four
      reopen_from_tw_state := fun hftw => by rw [notTw] at hftw; cases hftw
      saved_tw := fun hftw => by rw [notTw] at hftw; cases hftw }

/-- Setting `ecn.ece_owed` only under `agreed.ecn = .On` preserves `RowTwFacts`. -/
theorem RowTwFacts.of_arrive_ecn {B E : Type} {c : conn.Conn B E}
    (facts : RowTwFacts c) (cwr ceAcc : Bool) :
    let ece1 := if (match c.agreed.ecn with | .On => true | .Off => false) && cwr then false
      else c.ecn.ece_owed
    let ece2 := if ceAcc && (match c.agreed.ecn with | .On => true | .Off => false) then true
      else ece1
    RowTwFacts { c with incarnation.ecn.ece_owed := ece2 } := by
  refine
    { keep_alive_off_probes := facts.keep_alive_off_probes
      tw_probes := facts.tw_probes
      ecn_off_quiet := fun hft hoff => ?_
      reopen_from_tw_state := facts.reopen_from_tw_state
      saved_tw := facts.saved_tw }
  dsimp only
  have hecn : (match c.agreed.ecn with | .On => true | .Off => false) = false := by
    change (match c.incarnation.agreed.ecn with | .On => true | .Off => false) = false
    have h0 : c.incarnation.agreed.ecn = .Off := hoff
    rw [h0]
  simp only [hecn, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  exact facts.ecn_off_quiet hft hoff

/-- `arrive.Conn.close_row` preserves `RowTwFacts`. -/
theorem RowTwFacts.of_close_row {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {c c' : conn.Conn B E}
    (h : arrive.Conn.close_row bR bM eR eM c = ok c') :
    RowTwFacts c' := by
  rw [close_row_spec] at h
  obtain rfl := ok_inj h
  refine
    { keep_alive_off_probes := fun hft => False.elim hft
      tw_probes := fun htw => by cases htw
      ecn_off_quiet := fun hft => False.elim hft
      reopen_from_tw_state := fun hftw => by simp [reopenStateNoneVal] at hftw
      saved_tw := fun hftw => by simp [reopenStateNoneVal] at hftw }

/-- `arrive.Conn.listen_again` preserves `RowTwFacts`. -/
theorem RowTwFacts.of_listen_again {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {c c' : conn.Conn B E}
    (h : arrive.Conn.listen_again bR bM eR eM c = ok c') :
    RowTwFacts c' := by
  obtain ⟨_, _, _, run, eq, _, _, hftw, _⟩ := listen_again_spec bR bM eR eM c
  rw [run] at h
  obtain rfl := ok_inj h
  rw [eq]
  refine
    { keep_alive_off_probes := fun hft => False.elim hft
      tw_probes := fun htw => by cases htw
      ecn_off_quiet := fun hft => False.elim hft
      reopen_from_tw_state := fun hfalse => absurd hfalse (by simp [hftw])
      saved_tw := fun hfalse => absurd hfalse (by simp [hftw]) }

/-- Helper: `user.Conn.start_sending` clears both run slices (`len := 0#usize, dropped := 0#u64`),
resets `probes_unanswered = 0#u8` and `ecn.ece_owed = false`, and preserves `reopen`
and `challenge`. -/
theorem start_sending_tw_challenge_facts {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lw : PoolProofs.Lawful bR bM) {c c' : conn.Conn B E}
    (h : user.Conn.start_sending bR bM eR eM c = ok c') :
    c'.probes_unanswered = 0#u8 ∧
    c'.incarnation.ecn.ece_owed = false ∧
    c'.reopen = c.reopen ∧
    c'.incarnation.challenge = c.incarnation.challenge ∧
    c'.now = c.now := by
  unfold user.Conn.start_sending at h
  obtain ⟨start, _, hs1, _⟩ := seat_iss_spec bR bM eR eM c 0#u32
  rw [hs1, bind_ok] at h
  unfold assemble.Runs.clear ring.Ring.clear ring.Ring.capacity at h
  simp only [bind_ok, lw.as_ref] at h
  obtain ⟨_, hsh, _⟩ := shift_for_spec (Slice.len (lw.view c.recv_buffer.storage))
  rw [hsh, bind_ok] at h
  obtain ⟨tc, htc, config⟩ := ok_of_spec RttProofs.config_default_spec
  rw [htc, bind_ok] at h
  obtain ⟨t, ht, _⟩ := ok_of_spec
    (RttProofs.tcp_new_spec tc (by rw [config]; simp [RttSpec.Tcp.Config.Valid]))
  rw [ht, bind_ok] at h
  obtain ⟨cg, hcg, _⟩ := congestion_opened_spec conn.DEFAULT_MSS_V4 start .Partial
    (by simp [conn.DEFAULT_MSS_V4])
  rw [hcg, bind_ok] at h
  simp only [lift, bind_ok] at h
  rw [settle_idle_spec, bind_ok] at h
  obtain ⟨_, _, _, _, hs2, _⟩ := start_idle_spec bR bM eR eM _
  rw [hs2, bind_ok] at h
  obtain ⟨_, hm, _⟩ := TcpLayerTopHandshakeConnSpecs.refresh_cold_mask_spec bR bM eR eM _
  rw [hm] at h
  obtain rfl := ok_inj h
  exact ⟨rfl, by simp [conn.EcnState.OFF], rfl, rfl, rfl⟩

/-- Helper: `arrive.Conn.agree` preserves `probes_unanswered`, `ecn`, `reopen`,
and `challenge`. -/
theorem agree_tw_challenge_facts {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {c c' : conn.Conn B E} {mss : Option U16} {ws : Option U8}
    {stamps : Option (U32 × U32)} {sack_perm : fictionet_proto_tcp.segment.Permitted}
    {offered_shift : U8}
    (h : arrive.Conn.agree bR bM eR eM c mss ws stamps sack_perm offered_shift = ok c') :
    c'.probes_unanswered = c.probes_unanswered ∧
    c'.incarnation.ecn = c.incarnation.ecn ∧
    c'.reopen = c.reopen ∧
    c'.incarnation.challenge = c.incarnation.challenge ∧
    c'.now = c.now := by
  unfold arrive.Conn.agree at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, hm, _⟩ := TcpLayerTopHandshakeConnSpecs.refresh_cold_mask_spec bR bM eR eM _
  rw [hm] at h
  obtain rfl := ok_inj h
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Helper: `arrive.Conn.offer_syn_window` preserves `state`, `probes_unanswered`,
`ecn`, `reopen`, `challenge`, and `now`. -/
theorem offer_syn_window_tw_challenge_facts {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {c c' : conn.Conn B E}
    (h : arrive.Conn.offer_syn_window bR bM eR eM c = ok c') :
    c'.state = c.state ∧
    c'.probes_unanswered = c.probes_unanswered ∧
    c'.incarnation.ecn = c.incarnation.ecn ∧
    c'.reopen = c.reopen ∧
    c'.incarnation.challenge = c.incarnation.challenge ∧
    c'.now = c.now := by
  obtain ⟨_, rfl⟩ := TcpLayerArrive.offer_syn_window_result bR bM eR eM c c' h
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem offer_window_tw_challenge_facts {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {c c' : conn.Conn B E}
    (h : arrive.Conn.offer_window bR bM eR eM c = ok c') :
    c'.state = c.state ∧
    c'.probes_unanswered = c.probes_unanswered ∧
    c'.incarnation.ecn = c.incarnation.ecn ∧
    c'.reopen = c.reopen ∧
    c'.incarnation.challenge = c.incarnation.challenge ∧
    c'.now = c.now := by
  unfold arrive.Conn.offer_window seq.max64 at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  split at h <;> simp only [bind_ok] at h <;>
    (obtain rfl := ok_inj h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)

/-- `user.Conn.open_active` preserves `RowTwFacts`. -/
theorem RowTwFacts.of_open_active {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lw : PoolProofs.Lawful bR bM)
    {c c' : conn.Conn B E} {ends : conn.Ends} {now : U64}
    (h : user.Conn.open_active bR bM eR eM c ends now = ok (.Ok (), c')) :
    RowTwFacts c' := by
  unfold user.Conn.open_active at h
  obtain ⟨ref, _, h⟩ := bind_ok_inv h
  cases ref with
  | some _ => cases ok_inj h
  | none =>
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨s1, hs1, h⟩ := bind_ok_inv h
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨s3, hs3, h⟩ := bind_ok_inv h
    obtain ⟨_, hm, _⟩ := TcpLayerTopHandshakeConnSpecs.refresh_cold_mask_spec bR bM eR eM _
    rw [hm] at hs3
    obtain rfl := ok_inj hs3
    obtain rfl := (Prod.mk.inj (ok_inj h)).2
    obtain ⟨hp, hecn, _, _, _⟩ := start_sending_tw_challenge_facts lw hs1
    refine ⟨fun _ _ => hp, (fun htw => by cases htw), fun _ _ => hecn, ?_, ?_⟩
    · intro hftw
      simp [conn.ReopenState.NONE] at hftw
    · intro hftw
      simp [conn.ReopenState.NONE] at hftw

/-- `user.Conn.open_passive` from `Closed` produces a row satisfying `RowTwFacts`. -/
theorem RowTwFacts.of_open_passive {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {c c' : conn.Conn B E} {port : U16} {bound : conn.Bound}
    (closed : c.state = .Closed)
    (h : user.Conn.open_passive bR bM eR eM c port bound = ok (.Ok (), c')) :
    RowTwFacts c' := by
  obtain ⟨_, _, run, hcl⟩ := open_passive_spec bR bM eR eM c port bound
  rw [run] at h
  obtain rfl := (Prod.mk.inj (ok_inj h)).2
  have initialized := hcl.1 closed
  have hst := initialized.state
  have hftw := initialized.reopen_from_tw
  refine
    { keep_alive_off_probes := fun hft => by rw [hst] at hft; exact False.elim hft
      tw_probes := fun htw => by rw [hst] at htw; cases htw
      ecn_off_quiet := fun hft => by rw [hst] at hft; exact False.elim hft
      reopen_from_tw_state := fun hfalse => absurd hfalse (by simp [hftw])
      saved_tw := fun hfalse => absurd hfalse (by simp [hftw]) }

/-- `user.Conn.accept_syn` on a `Listen` row produces a row satisfying `RowTwFacts`. -/
theorem RowTwFacts.of_accept_syn {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lw : PoolProofs.Lawful bR bM)
    {c c' : conn.Conn B E} {mss : Option U16} {ws : Option U8}
    {sack_perm : fictionet_proto_tcp.segment.Permitted}
    {seg : arrive.Seg} {ends : conn.Ends} {now : U64}
    (facts : RowTwFacts c) (listen : c.state = .Listen)
    (h : user.Conn.accept_syn bR bM eR eM c mss ws sack_perm seg ends now = ok c') :
    RowTwFacts c' := by
  have hc_not_ftw : c.reopen.from_tw = false := by
    cases hftw : c.reopen.from_tw
    · rfl
    · have hsr := facts.reopen_from_tw_state hftw
      rw [listen] at hsr
      cases hsr
  unfold user.Conn.accept_syn at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  simp only [lift, bind_ok] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨s1, hs1, h⟩ := bind_ok_inv h
  obtain ⟨hp1, hecn1, hreop1, _, _⟩ := start_sending_tw_challenge_facts lw hs1
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨s2, hs2, h⟩ := bind_ok_inv h
  obtain ⟨hp2, hecn2, hreop2, _, _⟩ := agree_tw_challenge_facts hs2
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨s3, hs3, h⟩ := bind_ok_inv h
  obtain ⟨_, hm, _⟩ := TcpLayerTopHandshakeConnSpecs.refresh_cold_mask_spec bR bM eR eM _
  rw [hm] at hs3
  obtain rfl := ok_inj hs3
  obtain ⟨s4, hs4, h⟩ := bind_ok_inv h
  obtain ⟨hst4, hp4, hecn4, hreop4, _, _⟩ := offer_syn_window_tw_challenge_facts hs4
  obtain rfl := ok_inj h
  refine
    { keep_alive_off_probes := fun _ _ => hp4.trans (hp2.trans hp1)
      tw_probes := fun htw => by
        have hs : conn.State.SynReceived = conn.State.TimeWait := by
          have : s4.state = .SynReceived := hst4
          exact this.symm.trans htw
        cases hs
      ecn_off_quiet := fun _ _ => by
        change s4.incarnation.ecn.ece_owed = false
        rw [hecn4, hecn2]
        exact hecn1
      reopen_from_tw_state := fun hftw => by
        have : c.reopen.from_tw = true := by simpa [hreop4, hreop2, hreop1] using hftw
        rw [hc_not_ftw] at this
        cases this
      saved_tw := fun hftw => by
        have : c.reopen.from_tw = true := by simpa [hreop4, hreop2, hreop1] using hftw
        rw [hc_not_ftw] at this
        cases this }

/-- `arrive.Conn.reopen_from_time_wait` on a `TimeWait` row preserves `RowTwFacts`. -/
theorem RowTwFacts.of_reopen_from_time_wait {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM)
    {c c' : conn.Conn B E} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : arrive.Seg} {ends : conn.Ends} {now : U64}
    (facts : RowTwFacts c) (htw : c.state = .TimeWait)
    (h : arrive.Conn.reopen_from_time_wait bR bM eR eM c decoded seg ends now = ok c') :
    RowTwFacts c' := by
  obtain ⟨_, run, frame⟩ := reopen_from_time_wait_frame_spec bR bM eR eM lwB c decoded seg ends now
  rw [run] at h
  obtain rfl := ok_inj h
  refine
    { keep_alive_off_probes := fun _ _ => frame.probes_unanswered
      tw_probes := fun hst => by rw [frame.state] at hst; cases hst
      ecn_off_quiet := fun _ _ => by rw [frame.ecn]; simp [conn.EcnState.OFF]
      reopen_from_tw_state := fun _ => frame.state
      saved_tw := fun _ sv hsv => by
        rw [frame.reopen] at hsv
        cases Option.some.inj hsv
        exact ⟨facts.tw_probes htw,
          facts.ecn_off_quiet (by rw [htw]; trivial)⟩ }

/-- `arrive.Conn.restore_time_wait` preserves `RowTwFacts` from `saved_tw`. -/
theorem RowTwFacts.of_restore_time_wait {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {c c' : conn.Conn B E} {sv : conn.Incarnation}
    (facts : RowTwFacts c) (ftw : c.reopen.from_tw = true)
    (present : c.reopen.saved = some sv)
    (h : arrive.Conn.restore_time_wait bR bM eR eM c = ok c') :
    RowTwFacts c' := by
  obtain ⟨_, run, _⟩ := restore_time_wait_spec bR bM eR eM c sv present
  rw [run] at h
  obtain rfl := ok_inj h
  obtain ⟨hsv_p, hsv_e⟩ := facts.saved_tw ftw sv present
  exact
    { keep_alive_off_probes := fun _ _ => hsv_p
      tw_probes := fun _ => hsv_p
      ecn_off_quiet := fun _ hoff => hsv_e (by simpa [timeWaitRestoreRow] using hoff)
      reopen_from_tw_state := fun hfalse => by simp [timeWaitRestoreRow] at hfalse
      saved_tw := fun hfalse => by simp [timeWaitRestoreRow] at hfalse }

#print axioms hostTwFacts_of_tcp_new
#print axioms reset_closed_in_place_runs_cleared
#print axioms twRowFacts_of_hostTwFacts
#print axioms twRowFacts_of_rowReads
#print axioms time_wait_challenge_of_rowReads
#print axioms RowTwFacts.of_apply_setting_wf
#print axioms RowTwFacts.of_heard
#print axioms RowTwFacts.of_idle_sent
#print axioms RowTwFacts.of_enter_time_wait
#print axioms RowTwFacts.of_arrive_ecn
#print axioms RowTwFacts.of_close_row
#print axioms RowTwFacts.of_listen_again
#print axioms RowTwFacts.of_open_active
#print axioms RowTwFacts.of_open_passive
#print axioms RowTwFacts.of_accept_syn
#print axioms RowTwFacts.of_reopen_from_time_wait
#print axioms RowTwFacts.of_restore_time_wait

end TcpLayerTopCloseTwFacts
