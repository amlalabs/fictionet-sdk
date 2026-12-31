import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.Over
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.Arrive.Dispatch.ReplaceListenRowNowRel
import TcpLayer.Lemmas.Handshake.Conn.Ops.AcceptSynFullSpec
import TcpLayer.Lemmas.Handshake.Host.Specs.StepHostNonConnEventWith
import TcpLayer.Lemmas.Handshake.Recovery
import TcpLayer.Lemmas.Handshake.Specs.MatchesPeerSpec
import TcpLayer.Lemmas.Handshake.Specs.RowMatchesIncOfToHostLogEq
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.Row.Sack.Merge.SackIsLostOfHistory
import TcpLayer.Lemmas.RowsInvPlus.Arrive.ArriveOblRecordsOfRowsSame
import TcpLayer.Lemmas.RowsInvPlus.Kit
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Frame
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Inv.TopInv.RowsInvKeep
import TcpLayer.Lemmas.Frame.Host.Due
import TcpLayer.Lemmas.Frame.ToListen
import TcpLayer.Lemmas.Frame.Rows.Same
import TcpLayer.Effect.Conn.SendColdEmpty
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopHandshakeSpecs TcpLayerTopHandshakeRowSpecs TcpLayerTopHandshakeConnSpecs
open TcpLayerTopHandshakeHostSpecs TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeArriveDispatch
open TcpLayerTopRowsInvPlus TcpLayerTopArriveOver TcpLayerTopRowReads
open TcpLayerTopRowRecovery TcpLayerTopRowPath TcpLayerTopRowSack
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopRowsInvPlusArrive

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize}

/-- An arrival whose every state bumps one row's clock at the old witness: its
obligation at the witness (`lastRecords_of_bump`). -/
theorem recordsStep_of_rowBump {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l' : List (CallsEv Msg)} {h' : List LayerEv}
    (hr : RowBumpAt mem laws config key cookieKey deviceMtu s cs s' l' h') :
    TcpTopRel mem laws config key cookieKey deviceMtu s' l' h' ∧ RecordsStep mem laws config key cookieKey deviceMtu s cs s' l' := by
  refine ⟨hr.1, ?_⟩
  obtain ⟨-, reads, rows, notBefore, due, count, at_, row, x, slot, le, other, atRow⟩ := hr
  refine ⟨cs, reads, rows, notBefore, due, fun hold => ?_⟩
  refine recordsInv_step hold count other (fun _ _ => rfl) slot atRow (fun old => ?_)
  have hid : slotRecordId at_ ({ row with now := x } : conn.Conn Bf Rn) = slotRecordId at_ row := rfl
  rw [hid]
  exact TcpLayerTopRowsInvPlusSteps.lastRecords_of_bump x le old

theorem arriveOblRecords_of_rowBump {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {b : Bl}
    (H : ArriveOblOver mem config key cookieKey deviceMtu (RowBumpAt mem laws config key cookieKey deviceMtu s cs) s l h now b) :
    ArriveOblRecords mem laws config key cookieKey deviceMtu s cs l h now b :=
  ArriveOblOver.mono (fun _ _ _ hr => recordsStep_of_rowBump hr) H

/-- **The carried arrival over a kept row table.** An arrival whose `_with` form reads the
old row table at every witness holds over the carried relation. -/
theorem arriveOblPlus_of_rowsSame {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {b : Bl} (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (step : ∀ cs,
      HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey) →
      RowsInv mem laws config key cookieKey deviceMtu s cs l → NotBeforeInv deviceMtu mem laws s cs l → DueInv deviceMtu mem laws s cs l →
      ArriveOblOver mem config key cookieKey deviceMtu (RowsSameAt mem laws config key cookieKey deviceMtu s cs) s l h now b) :
    ArriveOblPlus mem laws config key cookieKey deviceMtu s l h now b :=
  arriveOblPlus_of_records H fun cs reads rows notBefore due =>
    arriveOblRecords_of_rowsSame (step cs reads rows notBefore due)

/-- **The carried arrival over one row's clock bump.** An arrival whose `_with` form bumps
one row's clock at every witness holds over the carried relation. -/
theorem arriveOblPlus_of_rowBump {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {b : Bl} (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (step : ∀ cs,
      HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey) →
      RowsInv mem laws config key cookieKey deviceMtu s cs l → NotBeforeInv deviceMtu mem laws s cs l → DueInv deviceMtu mem laws s cs l →
      ArriveOblOver mem config key cookieKey deviceMtu (RowBumpAt mem laws config key cookieKey deviceMtu s cs) s l h now b) :
    ArriveOblPlus mem laws config key cookieKey deviceMtu s l h now b :=
  arriveOblPlus_of_records H fun cs reads rows notBefore due =>
    arriveOblRecords_of_rowBump (step cs reads rows notBefore due)

/-- `recordsInv_gone` when `cs'` agrees with `cs` on every named record `n ∈ names (toHostLog l)`
other than `slotRecordId at_ row`. -/
theorem recordsInv_gone_named {s s' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize} {row row' : conn.Conn Bf Rn}
    (hold : RecordsInv deviceMtu laws s cs)
    (hrows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (count : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (other : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j)
    (cs_other : ∀ n, n ≠ slotRecordId at_ row → n ∈ names (toHostLog l) → cs' n = cs n)
    (cs_rest : ∀ n, n ≠ slotRecordId at_ row → cs' n = cs n ∨ cs' n = [])
    (slot : SlotSome mem s at_ row)
    (at_row : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows at_ = ok (some row'))
    (gone : ¬ HasFourTuple row'.state)
    (ends : RowEnd (bufLaw laws) row (cs (slotRecordId at_ row)) →
      RowEnd (bufLaw laws) row' (cs' (slotRecordId at_ row')) := by row_end_kept) :
    RecordsInv deviceMtu laws s' cs' :=
  recordsInv_step_named hold hrows count other cs_other cs_rest slot at_row
    (fun _ => LastRecords.of_not_four gone) ends

/-- Any slot step that leaves `row'.state = .Closed ∨ row'.state = .Listen` preserves `RecordsInv`. -/
theorem recordsInv_of_closed_or_listen {s s' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize} {row row' : conn.Conn Bf Rn}
    (hold : RecordsInv deviceMtu laws s cs)
    (hrows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (count : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (other : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j)
    (cs_other : ∀ n, n ≠ slotRecordId at_ row → n ∈ names (toHostLog l) → cs' n = cs n)
    (cs_rest : ∀ n, n ≠ slotRecordId at_ row → cs' n = cs n ∨ cs' n = [])
    (slot : SlotSome mem s at_ row)
    (at_row : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows at_ = ok (some row'))
    (hcl : row'.state = .Closed ∨ row'.state = .Listen)
    (ends : RowEnd (bufLaw laws) row (cs (slotRecordId at_ row)) →
      RowEnd (bufLaw laws) row' (cs' (slotRecordId at_ row')) := by row_end_kept) :
    RecordsInv deviceMtu laws s' cs' :=
  recordsInv_gone_named hold hrows count other cs_other cs_rest slot at_row
    (by rcases hcl with h | h <;> rw [h] <;> exact id) ends

/-! ## Witness preservation across non-connection host events and row-table equivalences -/

/-- `RowsInv`, `NotBeforeInv`, and `DueInv` depend on `s` only through `s.rows`, `s.clock`,
and `s.reports_owed`. -/
theorem witness_of_rows_clock_rep {s0 s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {cs : Nat → List (Inc Msg)}
    (_hrep : s0.reports_owed = s.reports_owed) (hclk : s0.clock = s.clock)
    (hcnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s0.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (hrow : ∀ j, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s0.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j)
    (hrows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (hnb : NotBeforeInv deviceMtu mem laws s cs l)
    (hdue : DueInv deviceMtu mem laws s cs l)
    (hs'_gen : s0.generation = s.generation := by first | rfl | assumption) :
    RowsInv mem laws config key cookieKey deviceMtu s0 cs l ∧ NotBeforeInv deviceMtu mem laws s0 cs l ∧
      DueInv deviceMtu mem laws s0 cs l := by
  have hslot_iff : ∀ i r, SlotSome mem s0 i r ↔ SlotSome mem s i r := by
    intro i r; simp only [SlotSome, hcnt, hrow]
  have hact_iff : ∀ i r inc, ActiveRowInc deviceMtu mem laws s0 cs l i r inc ↔ ActiveRowInc deviceMtu mem laws s cs l i r inc := by
    intro i r inc; simp only [ActiveRowInc, hslot_iff]
  have hown_iff : ∀ nm inc, ActiveRowOwns deviceMtu mem laws s0 l nm inc ↔ ActiveRowOwns deviceMtu mem laws s l nm inc := by
    intro nm inc; simp only [ActiveRowOwns, hslot_iff]
  refine ⟨?_, ?_, ?_⟩
  · exact
      TcpLayerTopFrameRows.rowsInv_same_slots (gen := hs'_gen) hrows hcnt (fun i r hs => (hslot_iff i r).mp hs)
        (fun _ h => h) (fun _ _ _ h => h) (fun i r inc ha => (hact_iff i r inc).mp ha)
        (fun nm inc h => (hown_iff nm inc).mpr h) (fun _ _ _ _ _ h => h)
  · exact
      { rto_floor := fun i r inc ha => hnb.rto_floor i r inc ((hact_iff i r inc).mp ha)
        persist_floor := fun i r inc ha => hnb.persist_floor i r inc ((hact_iff i r inc).mp ha)
        persist_at_una := fun i r inc ha => by
          rw [hclk]
          exact hnb.persist_at_una i r inc ((hact_iff i r inc).mp ha)
        time_wait_exact := fun i r inc ha => hnb.time_wait_exact i r inc ((hact_iff i r inc).mp ha)
        time_wait_only := fun i r hs => hnb.time_wait_only i r ((hslot_iff i r).mp hs)
        user_timeout_valid := fun i r hs => hnb.user_timeout_valid i r ((hslot_iff i r).mp hs)
        idle_positive_and_eligible := fun i r hs => hnb.idle_positive_and_eligible i r ((hslot_iff i r).mp hs)
        idle_deadlines_exact := fun i r hs => hnb.idle_deadlines_exact i r ((hslot_iff i r).mp hs)
        rtt_min_floor := fun i r hs => hnb.rtt_min_floor i r ((hslot_iff i r).mp hs)
        timers_wake_eq := fun i r hs => hnb.timers_wake_eq i r ((hslot_iff i r).mp hs) }
  · exact
      TcpLayerTopFrameHostDue.due_after_slots (Nat.le_of_eq (by rw [hclk]))
        (fun _ h => h) hdue
        (fun i r inc ha => Or.inr ((hact_iff i r inc).mp ha))
        (fun i r hs => Or.inr ((hslot_iff i r).mp hs))

/-- `tcpTopRel_of_owed_view_eq` at a named witness `cs`. -/
theorem tcpTopRel_of_owed_view_eq_with {s0 s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {cs : Nat → List (Inc Msg)}
    (hview : (owedLaw laws).view s0.owed = (owedLaw laws).view s.owed)
    (hstart : s0.owed_start = s.owed_start) (hlen : s0.owed_len = s.owed_len)
    (hkey : s0.key = s.key) (hturn : s0.turn = s.turn)
    (hrep : s0.reports_owed = s.reports_owed) (hadv : s0.advice_owed = s.advice_owed)
    (hdm : s0.deferred_mask = s.deferred_mask) (hda : s0.deferred_at = s.deferred_at)
    (hclk : s0.clock = s.clock)
    (hcnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s0.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (hrow : ∀ j, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s0.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j)
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hrows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (hnb : NotBeforeInv deviceMtu mem laws s cs l)
    (hdue : DueInv deviceMtu mem laws s cs l)
    (hs'_gen : s0.generation = s.generation := by first | rfl | assumption)
    (hs'_ck : s0.cookies = s.cookies := by first | rfl | assumption)
    (hs'_am : s0.cookie_ack_mtu = s.cookie_ack_mtu := by first | rfl | assumption)
    (hs'_dev : s0.device_mtu = s.device_mtu := by first | rfl | assumption) :
    TcpTopRel mem laws config key cookieKey deviceMtu s0 l h ∧ RowsInv mem laws config key cookieKey deviceMtu s0 cs l ∧
      NotBeforeInv deviceMtu mem laws s0 cs l ∧ DueInv deviceMtu mem laws s0 cs l :=
  ⟨tcpTopRel_of_owed_view_eq (hs'_ck := hs'_ck) (hs'_am := hs'_am) (hs'_dev := hs'_dev) hview hstart hlen hkey hturn hrep hadv hdm hda hclk hcnt hrow hRel,
   witness_of_rows_clock_rep hrep hclk hcnt hrow hrows hnb hdue⟩

/-- Witness preservation (`HostReads`, `RowsInv`, `NotBeforeInv`, `DueInv` at the same `cs`)
when appending a non-`.conn` host event `ev` (`toHostLog [ev] = [he]`) and advancing the host
clock to `eff`. -/
theorem witness_of_non_conn_ev {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} (now eff : U64) (ev : CallsEv Msg) (he : HostEv Msg)
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (heff : eff.val = max s.clock.val (callTime now))
    (hthl_ev : toHostLog [ev] = [he])
    (hnc : ∀ nm x, he ≠ .conn nm x)
    (htime_ev : ev.time = some ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now))
    (htime_he : he.time = some ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now))
    (hnot_ref : ∀ t0 aw la, he ≠ .refused t0 aw la .portInUse)
    {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hrows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hnb : NotBeforeInv deviceMtu mem laws s cs l) (hdue : DueInv deviceMtu mem laws s cs l)
    (hevok : EvOk (tcpNamedConfigOf config.receive_bytes deviceMtu key).host.mmsSAtOpen cs (toHostLog l) he (tcpNamedConfigOf config.receive_bytes deviceMtu key).host.dropListenSynFin
      ((tcpCookieTags cookieKey).map fun tag => ⟨tag, (tcpNamedConfigOf config.receive_bytes deviceMtu key).host.mmsR⟩)) :
    HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (l ++ [ev])) cs (tcpCookieTags cookieKey) ∧
    RowsInv mem laws config key cookieKey deviceMtu { s with clock := eff } cs (l ++ [ev]) ∧
    NotBeforeInv deviceMtu mem laws { s with clock := eff } cs (l ++ [ev]) ∧
    DueInv deviceMtu mem laws { s with clock := eff } cs (l ++ [ev]) := by
  let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
  let t := r.clock l now
  let s1 : Tcp M Bf Rn Rw Ow := { s with clock := eff }
  have hhost_le : ∀ a ∈ toHostLog l, ∀ ta, a.time = some ta → ta ≤ t := fun a ha ta hta =>
    Nat.le_trans (hRel.clock_inv.host_time_le a ha ta hta)
      (by rw [hRel.clock_inv.clock_eq]; exact Nat.le_max_right _ _)
  have hle_lat : r.latest l ≤ t := Nat.le_max_right _ _
  have hclk_le : s.clock.val ≤ eff.val := by rw [heff]; exact Nat.le_max_left _ _
  have hthl : toHostLog (l ++ [ev]) = toHostLog l ++ [he] := by rw [toHostLog_append, hthl_ev]
  have hnames : HostForm.names (toHostLog (l ++ [ev])) = HostForm.names (toHostLog l) := by
    rw [hthl]; exact names_snoc_non_conn _ he hnc
  have hlat_eq : r.latest (l ++ [ev]) = t := latest_snoc_eq_clock l ev now htime_ev
  have hreads' : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (l ++ [ev])) cs (tcpCookieTags cookieKey) := by
    rw [hthl]
    exact hostReads_snoc_non_conn hreads hrows.handOffs_complete hnc htime_he hhost_le hevok hnot_ref
  have hrm_mp : ∀ nm row inc,
      RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm row inc →
      RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (l ++ [ev]) nm row inc := fun _ _ _ hrm =>
    (rowMatchesInc_snoc_non_conn hthl hnc).mpr hrm
  have hrm_mpr : ∀ nm row inc,
      RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (l ++ [ev]) nm row inc →
      RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm row inc := fun _ _ _ hrm =>
    (rowMatchesInc_snoc_non_conn hthl hnc).mp hrm
  have hact_mp : ∀ i row inc, ActiveRowInc deviceMtu mem laws s1 cs (l ++ [ev]) i row inc →
      ActiveRowInc deviceMtu mem laws s cs l i row inc := fun _ _ _ ⟨h1, h2, h3, h4⟩ =>
    ⟨h1, h2, h3, hrm_mpr _ _ _ h4⟩
  have hown_mpr : ∀ nm inc, ActiveRowOwns deviceMtu mem laws s l nm inc →
      ActiveRowOwns deviceMtu mem laws s1 (l ++ [ev]) nm inc := fun _ _ ⟨i, row, h1, h2, h3, h4⟩ =>
    ⟨i, row, h1, h2, h3, hrm_mp _ _ _ h4⟩
  refine ⟨hreads', ?_, ?_, ?_⟩
  · exact
      TcpLayerTopFrameRows.rowsInv_same_slots hrows rfl (fun _ _ h => h)
        (fun nm h => by rwa [hnames] at h) hrm_mp hact_mp hown_mpr
        (fun nm hnm inc hinc hend _ => TcpLayerTopHandshakeRecovery.closed_inc_timed_of_old hRel.clock_inv
          hreads hrows hreads' (by rwa [← hnames]) hnm rfl hinc hend (by rw [hlat_eq]; exact hle_lat))
        (suffix := [he]) (appended := hthl)
        (noHandoff := fun nm x _ present => (hnc nm x (List.mem_singleton.mp present).symm).elim)
        (kept := hrows.timers_kept.append fun _ _ _ _ _ member => by
          cases List.mem_singleton.mp member; cases hthl_ev)
  · exact
      { rto_floor := fun i row inc ha => hnb.rto_floor i row inc (hact_mp i row inc ha)
        persist_at_una := fun i row inc ha =>
          (hnb.persist_at_una i row inc (hact_mp i row inc ha)).clock_mono hclk_le
        persist_floor := fun i row inc ha => hnb.persist_floor i row inc (hact_mp i row inc ha)
        time_wait_exact := fun i row inc ha => hnb.time_wait_exact i row inc (hact_mp i row inc ha)
        time_wait_only := hnb.time_wait_only
        user_timeout_valid := hnb.user_timeout_valid
        idle_positive_and_eligible := hnb.idle_positive_and_eligible
        idle_deadlines_exact := hnb.idle_deadlines_exact
        rtt_min_floor := hnb.rtt_min_floor
        timers_wake_eq := hnb.timers_wake_eq }
  · exact
      TcpLayerTopFrameHostDue.due_after_slots (by show s.clock.val ≤ eff.val; rw [heff]; exact Nat.le_max_left _ _)
        (fun _ h => List.mem_append_left _ h) hdue
        (fun i r inc ha => Or.inr (hact_mp i r inc ha))
        (fun _ _ hs => Or.inr hs)

/-! ## `LISTEN` unmatched / non-SYN / full-queue / rejected zero-MSS SYN arrivals -/

/-- `replace_listen_row_now_rel` at a named witness `cs`. -/
theorem replace_listen_row_now_with {s s_a s_b : Tcp M Bf Rn Rw Ow}
    {l' : List (CallsEv Msg)} {h' : List LayerEv} {cs : Nat → List (Inc Msg)}
    (at_ : Usize) (eff : U64) (row : conn.Conn Bf Rn)
    (hlis : row.state = .Listen)
    (h_o : s_a.owed = s_b.owed) (h_os : s_a.owed_start = s_b.owed_start)
    (h_ol : s_a.owed_len = s_b.owed_len) (h_k : s_a.key = s_b.key)
    (h_t : s_a.turn = s_b.turn) (h_rep : s_a.reports_owed = s_b.reports_owed)
    (h_adv : s_a.advice_owed = s_b.advice_owed)
    (h_dm : s_a.deferred_mask = s_b.deferred_mask) (h_da : s_a.deferred_at = s_b.deferred_at)
    (h_ca : s_a.clock = eff) (h_cb : s_b.clock = eff)
    (h_cnta : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s_a.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (h_cntb : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s_b.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (h_rne : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s_a.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s_b.rows j)
    (h_rat_a : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s_a.rows at_ =
      ok (some { row with now := eff }))
    (hslot_b : SlotSome mem s_b at_ row)
    (hR : TcpTopRel mem laws config key cookieKey deviceMtu s_b l' h')
    (hreads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l') cs (tcpCookieTags cookieKey))
    (hrows : RowsInv mem laws config key cookieKey deviceMtu s_b cs l')
    (hnb : NotBeforeInv deviceMtu mem laws s_b cs l') (hdue : DueInv deviceMtu mem laws s_b cs l')
    (hs'_gen : s_a.generation = s_b.generation := by first | rfl | assumption)
    (hs'_ck : s_a.cookies = s_b.cookies := by first | rfl | assumption)
    (hs'_am : s_a.cookie_ack_mtu = s_b.cookie_ack_mtu := by first | rfl | assumption)
    (hs'_dev : s_a.device_mtu = s_b.device_mtu := by first | rfl | assumption) :
    TcpTopRel mem laws config key cookieKey deviceMtu s_a l' h' ∧ RowsInv mem laws config key cookieKey deviceMtu s_a cs l' ∧
      NotBeforeInv deviceMtu mem laws s_a cs l' ∧ DueInv deviceMtu mem laws s_a cs l' := by
  let row2 : conn.Conn Bf Rn := { row with now := eff }
  have noPair : ¬ HasFourTuple row2.state := by change ¬ HasFourTuple row.state; rw [hlis]; exact id
  have hrm_iff : ∀ inc,
      RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ row) row2 inc ↔
      RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ row) row inc := fun inc =>
    ⟨fun hrm =>
      { hrm with
        sent_le_now := fun _ _ => by rw [(hrm.listen_sync hlis).2.2.1]; rfl
        ts_sync := fun hf => False.elim (noPair hf)
        window_probe_sync := hrm.window_probe_sync.row_frame (fun four up => ⟨four, up⟩) rfl (TcpEffect.probing_frame rfl rfl)
        ka_owed_rxs_due := fun hf => False.elim (noPair hf) },
     fun hrm =>
      { hrm with
        sent_le_now := fun _ _ => by rw [(hrm.listen_sync hlis).2.2.1]; rfl
        ts_sync := fun hf => False.elim (noPair hf)
        window_probe_sync := hrm.window_probe_sync.row_frame (fun four up => ⟨four, up⟩) rfl (TcpEffect.probing_frame rfl rfl)
        ka_owed_rxs_due := fun hf => False.elim (noPair hf) }⟩
  have hact_iff : ∀ inc,
      TcpLayerTopTimersTickSlot.ActiveAt deviceMtu laws cs l' at_ row2 inc ↔
      TcpLayerTopTimersTickSlot.ActiveAt deviceMtu laws cs l' at_ row inc := fun inc =>
    ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, (hrm_iff inc).mp h3⟩,
     fun ⟨h1, h2, h3⟩ => ⟨h1, h2, (hrm_iff inc).mpr h3⟩⟩
  refine TcpLayerTopTimersTickFrame.rel_of_slot_update_with_records hR hreads hrows hnb hdue hslot_b
    ⟨h_ca.trans h_cb.symm, h_o, h_os, h_ol, h_k, hs'_gen, h_t, h_dm, h_da, h_cnta.trans h_cntb.symm, h_rne, h_rat_a, hs'_ck, hs'_am, hs'_dev⟩
    (fun h => h_rep.trans h) (fun h => h_adv.trans h) rfl rfl rfl rfl rfl rfl rfl rfl
    (fun inc hrm => (hrm_iff inc).mpr hrm) (fun hinv => ?_)
  rw [h_ca, h_rep, h_adv]
  have hnow_le : row.now.val ≤ eff.val := by
    have := hinv.row_now_le; rwa [h_cb] at this
  exact
    { hinv with
      row_now_le := Nat.le_refl _
      row_ecn_hold_clock := hinv.row_ecn_hold_clock.of_frame rfl id rfl (by rw [h_cb])
        (now := hnow_le)
      row_fresh_isn := hinv.row_fresh_isn.of_frame id rfl rfl rfl rfl rfl (by rw [h_cb])
      slot_wf := by
        have hwf := hinv.slot_wf
        refine { hwf with
            closed := (fun hc => False.elim (conn.State.noConfusion (hlis.symm.trans hc)))
            listener := (fun _ => by
                obtain ⟨hwk, inc, hlast, hrm, hpos⟩ := hwf.listener hlis
                exact ⟨hwk, inc, hlast, (hrm_iff inc).mpr hrm, hpos⟩)
            connected := fun hf => False.elim (noPair hf) }
      reopen_saved_sync := fun inc ha hftw => by
        have h0 := hinv.reopen_saved_sync inc ((hact_iff inc).mp ha) hftw
        rw [hlis] at h0; cases h0.1
      rto_floor := fun inc ha hne => by
        obtain ⟨t_arm, ht1, ht2⟩ := hinv.rto_floor inc ((hact_iff inc).mp ha) hne
        exact ⟨t_arm, Nat.le_trans ht1 hnow_le, ht2⟩
      persist_floor := fun inc ha hne => by
        obtain ⟨t_arm, ht1, ht2⟩ := hinv.persist_floor inc ((hact_iff inc).mp ha) hne
        exact ⟨t_arm, Nat.le_trans ht1 hnow_le, ht2⟩
      persist_at_una := fun inc ha => by
        have hp := hinv.persist_at_una inc ((hact_iff inc).mp ha)
        rwa [h_cb] at hp
      time_wait_exact := fun _ _ htw => by change row.state = .TimeWait at htw; rw [hlis] at htw; cases htw
      idle_positive_and_eligible := fun hne => by
        obtain ⟨helig, t_arm, ht1, ht2⟩ := hinv.idle_positive_and_eligible hne
        exact ⟨helig, t_arm, Nat.le_trans ht1 hnow_le, ht2⟩
      idle_deadlines_exact := ⟨hinv.idle_deadlines_exact.1, hinv.idle_deadlines_exact.2.1,
        hinv.idle_deadlines_exact.2.2.1, hinv.idle_deadlines_exact.2.2.2.1,
        KaOwedDue.frame hinv.idle_deadlines_exact.2.2.2.2 rfl rfl rfl rfl rfl rfl rfl hnow_le⟩
      owed_conn_replies := fun inc ha hne =>
        owedHeld_frame (hinv.owed_conn_replies inc ((hact_iff inc).mp ha) hne) id
          (Nat.le_of_eq (by rw [h_cb]))
          rfl rfl rfl rfl rfl rfl rfl rfl rfl
      active_open_syn_due := fun _ _ hss => by change row.state = .SynSent at hss; rw [hlis] at hss; cases hss
      ack_deadline_armed := fun inc idx rx ha => by
        have h := hinv.ack_deadline_armed inc idx rx ((hact_iff inc).mp ha)
        rwa [h_cb] at h
      unacked_rto_armed := fun inc t0 ha => by
        have h := hinv.unacked_rto_armed inc t0 ((hact_iff inc).mp ha)
        rwa [h_cb] at h
      unacked_retransmit_armed := fun inc ha => by
        have h := hinv.unacked_retransmit_armed inc ((hact_iff inc).mp ha)
        rwa [h_cb] at h
      window_waits := fun inc ha => (hinv.window_waits inc ((hact_iff inc).mp ha)).of_frame id hnow_le
      fin_queued_progress := fun inc ha => by
        have h := hinv.fin_queued_progress inc ((hact_iff inc).mp ha)
        rwa [h_cb] at h
      fin_queued_ready := fun inc ha => hinv.fin_queued_ready inc ((hact_iff inc).mp ha)
      text_kept := fun inc ha => (hinv.text_kept inc ((hact_iff inc).mp ha)).of_frame id
      resend_kept := fun inc ha =>
        (hinv.resend_kept inc ((hact_iff inc).mp ha)).of_frame id (Nat.le_of_eq (by rw [h_cb]))
      unsent_progress := fun _ _ hft => False.elim (noPair hft)
      pending_report_pullable := fun inc ha => hinv.pending_report_pullable inc ((hact_iff inc).mp ha) }

/-- The listener selected in storage owns the RFC listening endpoint for this decoded pair. -/
theorem selected_listener_dispatch_arrive
    {host : Tcp M Bf Rn Rw Ow} {log : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)}
    (src dst : fictionet_core.addresses.Address) (net : fictionet_proto_tcp.segment.Network)
    (sp dp : U16) (slot : Usize) (row : conn.Conn Bf Rn)
    (network : network_of src dst = ok (some net))
    (find : Tcp.find_for mem host net sp dp = ok (some slot))
    (selected : SlotSome mem host slot row) (state : row.state = .Listen)
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog log) cs (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu host cs log) :
    dp = row.ends.local_port ∧ ∀ incoming : HostForm.Arriving,
      incoming.pair = ⟨⟨tcpToAddr dst, UInt16.ofNat dp.val⟩, ⟨tcpToAddr src, UInt16.ofNat sp.val⟩⟩ →
      discardsSyn incoming.arrival = false → discardsBroadcast incoming.arrival = false →
      ∃ listener, Lookup.Dispatch (held cs (toHostLog log)) incoming.pair incoming.arrival (.listen listener) ∧
        Holds cs (toHostLog log) (slotRecordId slot row) (.listen listener) := by
  obtain ⟨count, countRun, _⟩ := rows.count_ok
  obtain ⟨lookup, lookupRun, found, _⟩ := find_for_spec laws.rows host count countRun net sp dp
  rw [find] at lookupRun
  obtain rfl := ok_inj lookupRun
  obtain ⟨selectedRow, ⟨_, _, _, selectedRead⟩, matchResult⟩ := found slot rfl
  have ⟨_, _, _, rowRead⟩ := selected
  have selectedEq : selectedRow = row := Option.some.inj (ok_inj (selectedRead.symm.trans rowRead))
  subst selectedRow
  obtain ⟨listenerMatch, noConn⟩ : MatchesPeerListen row net dp ∧
      ∀ j other, SlotSome mem host j other → ¬ MatchesPeerConn other net sp dp := by
    rcases matchResult with conn | listener
    · exact False.elim (by simp [MatchesPeerConn, HasFourTuple, state] at conn)
    · exact listener
  refine ⟨listenerMatch.2.1.symm, fun incoming pair admitted unicast => ?_⟩
  let listener : Lookup.Awaits AddressesRoutes.Address :=
    ⟨boundToAddr row.bound, UInt16.ofNat row.ends.local_port.val, none⟩
  have named : Holds cs (toHostLog log) (slotRecordId slot row) (.listen listener) :=
    congrArg Lookup.Records.listening (recordAt_listen reads rows selected state)
  refine ⟨listener, ⟨?_, ?_, ?_, ?_⟩, named⟩
  · simp only [Lookup.discardsIngress]
    exact Bool.or_eq_false_iff.mpr ⟨unicast, admitted⟩
  · intro heldPair
    obtain ⟨j, other, stored, hst, endpoints⟩ :=
      (mem_held_tcbs_iff reads rows incoming.pair).mp heldPair
    rw [pair] at endpoints
    exact noConn j other stored ((matchesPeerConn_iff_endsToPair other src dst net _ _ network).mpr ⟨hst, endpoints⟩)
  · exact (mem_held_listening_iff reads rows listener).mpr ⟨slot, row, selected, state, rfl⟩
  · rw [pair]
    exact ((matchesPeerListen_iff_takes row src dst net _ _ network).mp listenerMatch).2

/-- `RecordsInv` preserved across a `SYN-SENT` `dropSilent` arrival. -/
theorem recordsInv_synSent_drop {s s' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize} {row : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc inc' : Inc Msg} {x : Rx} {m : RecvMore} (eff : U64) (ow : Bool)
    (hold : RecordsInv deviceMtu laws s cs)
    (hrows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (count : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (other : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j)
    (hslot : SlotSome mem s at_ row)
    (hss : row.state = .SynSent)
    (at_row : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows at_ =
      ok (some { row with now := eff, owes := ow }))
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hcs'_nm : cs' (slotRecordId at_ row) = init ++ [inc'])
    (hcs'_other : ∀ n, n ≠ slotRecordId at_ row → cs' n = cs n)
    (hle : row.now.val ≤ eff.val)
    (hact : x.d.action = .dropSilent)
    (hag : inc'.agreed = inc.agreed)
    (hlog : entries inc'.log = entries inc.log ++ [.received x m])
    (hsnd : sndState inc'.agreed inc'.proto = sndState inc.agreed inc.proto)
    (flag : inc.own.any Ev.isRebuilt = inc'.own.any Ev.isRebuilt := by cookie_flag) :
    RecordsInv deviceMtu laws s' cs' := by
  refine recordsInv_step_named hold hrows count other (fun n different _ => hcs'_other n different)
    (fun n different => .inl (hcs'_other n different)) hslot at_row (fun old => ?_)
    (fun _ => .of_four (by show HasFourTuple row.state; rw [hss]; trivial))
  have hid : slotRecordId at_ ({ row with now := eff, owes := ow } : conn.Conn Bf Rn) = slotRecordId at_ row := rfl
  rw [hid, hcs'_nm]; rw [hcs_nm] at old
  exact lastRecords_synSent_drop (flag := flag) eff ow old hss hle hact hag hlog hsnd

end

#print axioms arriveOblRecords_of_rowBump
#print axioms arriveOblPlus_of_rowsSame
#print axioms arriveOblPlus_of_rowBump
#print axioms recordsInv_gone_named
#print axioms recordsInv_of_closed_or_listen
#print axioms witness_of_rows_clock_rep
#print axioms tcpTopRel_of_owed_view_eq_with
#print axioms witness_of_non_conn_ev
#print axioms replace_listen_row_now_with
#print axioms selected_listener_dispatch_arrive
#print axioms recordsInv_synSent_drop
end TcpLayerTopRowsInvPlusArrive
