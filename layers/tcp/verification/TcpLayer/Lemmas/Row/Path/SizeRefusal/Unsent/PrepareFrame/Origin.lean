import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.PrepareFrame.Tcp.Prepare
import TcpLayer.Lemmas.Timers.Row.Emit.EmitRowWireSpec

/-! # A chosen row's origin facts with its path MSS set

What a prepare that chose the row in slot `at_` gives the emit and the
refusal steps (`RowOriginSpec`: the row ready to write, its plan and the
header) reads no path MSS: on the host with that row's path MSS set
(`RowsPath`) the same facts hold of the row with its path MSS set. The
readiness `PreparedRowReady` carries over field by field: the build, the
plan and the retransmission check that it names answer the same on the
row with its path MSS set (`PrepareFrame/Row`, `PrepareFrame/Read`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerSentFrame
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerPrepareFrame

variable {M Bf Rn Rw Ow : Type}

theorem planFacts_setPath {B E : Type} {c : conn.Conn B E} {pl : output.Plan} (pm : U64)
    (f : TcpLayerTopTimersBurstSent.PlanFacts c pl) :
    TcpLayerTopTimersBurstSent.PlanFacts (setPath pm c) pl :=
  ⟨f.seq_ge_una_or_ka, f.seq_le_max, f.progress, f.ka_exact⟩

theorem deniedRetransmission_setPath {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {c : conn.Conn B E} (pm : U64)
    (d : TcpLayerTopTimersBurstHost.DeniedRetransmission iR iM eR eM c) :
    TcpLayerTopTimersBurstHost.DeniedRetransmission iR iM eR eM (setPath pm c) := by
  obtain ⟨source, gate, checked, plan, t, hplan, hgate, hseq, hocc, hallow, hprep, hnow⟩ := d
  refine ⟨setPath pm source, setPath pm gate, setPath pm checked, plan, t, ?_, ?_, hseq, hocc, ?_, ?_, hnow⟩
  · rw [output_Conn_plan_pf]; exact hplan
  · rw [← hgate]
  · rw [arrive_Conn_retransmission_allowed_pf, hallow, map_ok']
  · rw [← hprep]

theorem preparedRowReady_setPath {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {c : conn.Conn B E} {built : output.Built} {len : Usize} (pm : U64)
    (r : TcpLayerTopTimersBurstHost.PreparedRowReady iR iM eR eM c built len) :
    TcpLayerTopTimersBurstHost.PreparedRowReady iR iM eR eM (setPath pm c) built len where
  len_eq := r.len_eq
  built_ok := by rw [output_Conn_build_pf]; exact r.built_ok
  plan_facts := planFacts_setPath pm r.plan_facts
  cold_tx_sound := r.cold_tx_sound
  tx_ok := r.tx_ok
  iss_una := r.iss_una
  iss_next := r.iss_next
  next_max := r.next_max
  una_max := r.una_max
  max_lt := r.max_lt
  rto_ge := r.rto_ge
  ka_ms_ok := r.ka_ms_ok
  ut_ms_ok := r.ut_ms_ok
  idle_ok := r.idle_ok
  plan_origin := r.plan_origin
  live := r.live
  occupied_not_time_wait := r.occupied_not_time_wait
  syn_seated := r.syn_seated
  unsent_syn := r.unsent_syn
  plan_start := r.plan_start
  planner_source := by
    rcases r.planner_source with ⟨source, hsrc, hcwnd, hplan⟩ | ⟨ht, hf, hs, ha, hd⟩
    · refine Or.inl ⟨setPath pm source, ?_, hcwnd, ?_⟩
      · rw [← hsrc]
      · rw [output_Conn_plan_pf]; exact hplan
    · exact Or.inr ⟨ht, hf, hs, ha, deniedRetransmission_setPath pm hd⟩
  first_syn_ack := r.first_syn_ack

theorem preparedPlanRuns_setPath (mem : memory.Memory M Bf Rn Rw Ow) {before after : conn.Conn Bf Rn}
    {key : Std.Array U8 32#usize} {built built' : output.Built} {clock : U64} {flags : U8} (pm : U64)
    (runs : TcpLayerTopTimersEmitRow.PreparedPlanRuns mem before after key built built' clock flags) :
    TcpLayerTopTimersEmitRow.PreparedPlanRuns mem (setPath pm before) (setPath pm after) key built built' clock flags := by
  rcases runs with single | ⟨middle, middleBuilt, first, last⟩
  · refine Or.inl ?_
    rw [plan_row_pf, single, map_ok']
  · refine Or.inr ⟨setPath pm middle, middleBuilt, ?_, ?_⟩
    · rw [plan_row_pf, first, map_ok']
    · rw [plan_row_pf, last, map_ok']

/-- The row in slot `at_` of a host whose table reads as `s'`'s, that row
with its path MSS set. -/
theorem slotSome_setPath {mem : memory.Memory M Bf Rn Rw Ow} {s' : Tcp M Bf Rn Rw Ow} {t₁ : Rw}
    {at_ : Usize} {pm : U64} {row : conn.Conn Bf Rn} (hP : RowsPath mem at_ pm s'.rows t₁)
    (slot : SlotSome mem s' at_ row) : SlotSome mem { s' with rows := t₁ } at_ (setPath pm row) := by
  obtain ⟨n, hc, hlt, hr⟩ := slot
  refine ⟨n, hP.count.trans hc, hlt, ?_⟩
  have := hP.row at_ _ hr
  rwa [Option.map_some, slotRow_at] at this

/-- **The origin facts carry over.** -/
theorem rowOriginSpec_setPath {mem : memory.Memory M Bf Rn Rw Ow} {key : Std.Array U8 32#usize}
    {s' : Tcp M Bf Rn Rw Ow} {now : U64}
    {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    {at_ : Usize} {pm : U64} {t₁ : Rw} (hP : RowsPath mem at_ pm s'.rows t₁)
    (origin : TcpLayerTopTimersRowEmit.RowOriginSpec mem key s' now hd at_) :
    TcpLayerTopTimersRowEmit.RowOriginSpec mem key { s' with rows := t₁ } now hd at_ := by
  obtain ⟨row, slot, ready, fin, span, notSyn, eff, rowNow, tos, htos, hsend, hdiv, init, ib, runs⟩ :=
    origin
  refine ⟨setPath pm row, slotSome_setPath hP slot, preparedRowReady_setPath pm ready, fin, span,
    notSyn, eff, rowNow, tos, ?_, hsend, hdiv, setPath pm init, ib,
    preparedPlanRuns_setPath mem pm runs⟩
  rw [conn_Conn_tx_tos_pf]; exact htos

/-- The rows chosen in slot `at_` of the host with that row's path MSS set
keep their TIME-WAIT deadlines. -/
theorem twLive_setPath {mem : memory.Memory M Bf Rn Rw Ow}
    (lawful : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {s' : Tcp M Bf Rn Rw Ow} {t₁ : Rw} {at_ : Usize} {pm : U64}
    (hP : RowsPath mem at_ pm s'.rows t₁)
    (twLive : ∀ c, SlotSome mem s' at_ c → DeferredTwLive s'.clock c) :
    ∀ c, SlotSome mem { s' with rows := t₁ } at_ c → DeferredTwLive s'.clock c := by
  intro c ⟨n, hc, hlt, hr⟩
  obtain ⟨o, _, hr0, _⟩ := lawful.1 s'.rows at_
  have h1 := hP.row at_ o hr0
  rw [h1] at hr
  have e := ok_inj' hr
  cases o with
  | none => cases e
  | some r =>
    rw [Option.map_some, slotRow_at] at e
    obtain rfl := Option.some.inj e
    exact twLive r ⟨n, hP.count.symm.trans hc, hlt, hr0⟩

end TcpLayerPrepareFrame
