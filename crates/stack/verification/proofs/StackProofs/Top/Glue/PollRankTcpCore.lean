import TcpLayer.Top.Assembly.Discharges.TcpMeetsRfcDischarged
import TcpLayer.Lemmas.NoHangs.Measure
import TcpLayer.Lemmas.NoHangs.Deferred.WorkLe
import TcpLayer.Lemmas.NoHangs.Deferred.PrepareWork
import TcpLayer.Lemmas.NoHangs.Deferred.WorkMove
import TcpLayer.Lemmas.NoHangs.Deferred.Ceiling
import TcpLayer.Lemmas.Timers.Burst.Host.PrepareEmitBurstLt
import TcpLayer.Top.Join.ResolutionWaiting
import TcpLayer.Top.NoHangs.UnsentWork
import CoreProofs.Lemmas.NoHangs

/-! # Same-clock TCP egress work rank

Defines `tcpEgressWork` (packing `retryBurst` and `tailHead` without
`reportsOwed` or `now`) and proves it never rises across idle `Tcp.prepare`,
is preserved by `Tcp.waiting_for_v6`, and drops strictly across every TCP
`emit`, `unsent`, `deferred`, and `waiting_for_v6` + `deferred` transition
while preserving `TcpTopInvPlus`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopTimersBurst TcpLayerNoHangs
open TcpLayerTopRowsInvPlus (TcpTopInvPlus)
open TcpLayerStepClock (effNow effNow_val stepped stepped_eq)
open TcpLayerTopTimersChosen (deferRow)

set_option autoImplicit false

namespace StackGlue.Poll

section TcpEgressCore

variable {M Bf Rn Rw Ow : Type}

/-- Same-clock TCP egress work: `(retryBurst, tailHead)` packed into `Nat`.
Independent of `now` and `reportsOwed`, so idle `Tcp.prepare` cannot raise
it when an internal tick queues a report, while every TCP egress emission,
refusal, and deferral strictly lowers it. -/
noncomputable def tcpEgressWork
    (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) : Nat :=
  retryBurst mem s * (B2 * (Usize.max + 1)) + tailHead mem s

/-- Reachable TCP invariant matching `TcpLayerTopAssemblyDischarges.tcp_meets_rfc_plus`. -/
def TcpLive (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : TcpProtoSpec.HostCalls.TcpHostConfig) (key : Std.Array U8 32#usize)
    (cookieKey : Option TcpCookieKey) (deviceMtu : U32)
    (s : Tcp M Bf Rn Rw Ow) : Prop :=
  ∃ l h, TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h

theorem tailHead_lt (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) :
    tailHead mem s < B2 * (Usize.max + 1) := by
  have live : owedLive mem s < B2 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) (L2_lt mem s)
  have cold := coldOwes_le mem s
  have whole := Nat.mul_le_mul_right (Usize.max + 1) (Nat.succ_le_of_lt live)
  rw [Nat.succ_mul] at whole
  unfold tailHead
  omega

theorem tcpEgressWork_le_of_workLe (mem : memory.Memory M Bf Rn Rw Ow)
    {s' s : Tcp M Bf Rn Rw Ow} (h : WorkLe mem s' s) :
    tcpEgressWork mem s' ≤ tcpEgressWork mem s := by
  have hlt := tailHead_lt mem s'
  unfold tcpEgressWork
  rcases h with hltB | ⟨hleB, hleT⟩
  · have hmul : (retryBurst mem s' + 1) * (B2 * (Usize.max + 1)) ≤
        retryBurst mem s * (B2 * (Usize.max + 1)) := Nat.mul_le_mul_right _ hltB
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega
  · have hmul := Nat.mul_le_mul_right (B2 * (Usize.max + 1)) hleB
    omega

theorem tcpEgressWork_lt_of_burst (mem : memory.Memory M Bf Rn Rw Ow)
    {s' s : Tcp M Bf Rn Rw Ow} (h : retryBurst mem s' < retryBurst mem s) :
    tcpEgressWork mem s' < tcpEgressWork mem s := by
  have hlt := tailHead_lt mem s'
  have hmul : (retryBurst mem s' + 1) * (B2 * (Usize.max + 1)) ≤
      retryBurst mem s * (B2 * (Usize.max + 1)) := Nat.mul_le_mul_right _ h
  rw [Nat.add_mul, Nat.one_mul] at hmul
  unfold tcpEgressWork
  omega

theorem tcpEgressWork_lt_of_tailHead (mem : memory.Memory M Bf Rn Rw Ow)
    {s' s : Tcp M Bf Rn Rw Ow}
    (hb : retryBurst mem s' ≤ retryBurst mem s)
    (ht : tailHead mem s' < tailHead mem s) :
    tcpEgressWork mem s' < tcpEgressWork mem s := by
  have hmul := Nat.mul_le_mul_right (B2 * (Usize.max + 1)) hb
  unfold tcpEgressWork
  omega

private theorem sumRows_eq_of_update_same (mem : memory.Memory M Bf Rn Rw Ow)
    {t1 t2 : Rw} (f : conn.Conn Bf Rn → Nat) {n at_ : Usize} {r1 r2 : conn.Conn Bf Rn}
    (hcnt1 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count t1 = ok n)
    (hcnt2 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count t2 = ok n)
    (hlt : at_.val < n.val)
    (hr1 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t1 at_ = ok (some r1))
    (hr2 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t2 at_ = ok (some r2))
    (hother : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t2 j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t1 j)
    (hsame : f r2 = f r1) :
    sumRows mem t2 f = sumRows mem t1 f := by
  have hupd := sumRows_update mem t1 t2 f n at_ r1 r2 hcnt1 hcnt2 hlt hr1 hr2 hother
  omega

/-- Updating a single row's `incarnation.wait_v6` leaves `retryBurst` and `tailHead`
(hence `tcpEgressWork`) unchanged. -/
theorem tcpEgressWork_eq_of_wait_v6_row (mem : memory.Memory M Bf Rn Rw Ow)
    {s s' : Tcp M Bf Rn Rw Ow} {n slot : Usize} {row : conn.Conn Bf Rn} {token : U128}
    (hfields : s' = { s with rows := s'.rows })
    (hcnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n)
    (hcnt' : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows = ok n)
    (hlt : slot.val < n.val)
    (hr : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows slot = ok (some row))
    (hr' : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows slot =
      ok (some { row with incarnation.wait_v6 := token }))
    (hother : ∀ j, j ≠ slot → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j) :
    retryBurst mem s' = retryBurst mem s ∧ tailHead mem s' = tailHead mem s ∧
      tcpEgressWork mem s' = tcpEgressWork mem s := by
  have hclk : s'.clock = s.clock := by rw [hfields]
  have hdm : s'.deferred_mask = s.deferred_mask := by rw [hfields]
  have hda : s'.deferred_at = s.deferred_at := by rw [hfields]
  have hol : s'.owed_len = s.owed_len := by rw [hfields]
  have hL6 : L6 s' = L6 s := by unfold L6; rw [hclk]
  have hL5 : L5 s' = L5 s := by unfold L5; rw [hdm, hda, hclk]
  have hL4 : L4 mem s' = L4 mem s :=
    sumRows_eq_of_update_same mem probeAnsBit hcnt hcnt' hlt hr hr' hother rfl
  have hL3 : L3 mem s' = L3 mem s := by
    unfold L3; rw [hclk]
    exact sumRows_eq_of_update_same mem (tickingCount s.clock) hcnt hcnt' hlt hr hr' hother rfl
  have hL2 : L2 mem s' = L2 mem s := by
    unfold L2; rw [hol]
    have := sumRows_eq_of_update_same mem resetBit hcnt hcnt' hlt hr hr' hother rfl
    omega
  have hL1 : L1 mem s' = L1 mem s :=
    sumRows_eq_of_update_same mem rowSendProgress hcnt hcnt' hlt hr hr' hother rfl
  have hBurst : burst mem s' = burst mem s := by
    unfold burst; rw [hL6, hL5, hL4, hL3, hL2, hL1]
  have hMss : mssBudget mem s' = mssBudget mem s :=
    sumRows_eq_of_update_same mem rowMssBudget hcnt hcnt' hlt hr hr' hother rfl
  have hRep : repairBudget mem s' = repairBudget mem s :=
    sumRows_eq_of_update_same mem (fun r => TcpLayerFlight.flightRetryWork r.flight)
      hcnt hcnt' hlt hr hr' hother rfl
  have hRB : retryBurst mem s' = retryBurst mem s := by
    unfold retryBurst; rw [hBurst, hMss, hRep]
  have hOwed : owedLive mem s' = owedLive mem s := by
    have same : TcpEffect.chosenOwed s' = TcpEffect.chosenOwed s :=
      TcpEffect.chosenOwed_congr (by rw [hdm]) (by rw [hfields])
    unfold owedLive; rw [hL2, same]
  have hCold : coldOwes mem s' = coldOwes mem s :=
    sumRows_eq_of_update_same mem coldOwesBit hcnt hcnt' hlt hr hr' hother rfl
  have hTH : tailHead mem s' = tailHead mem s := by
    unfold tailHead; rw [hOwed, hCold]
  refine ⟨hRB, hTH, ?_⟩
  unfold tcpEgressWork; rw [hRB, hTH]

/-- Recording the IPv6 resolution token via `Tcp.waiting_for_v6` preserves
`retryBurst`, `tailHead`, and `tcpEgressWork`. -/
theorem tcp_waiting_v6_preserves_egressWork
    (mem : memory.Memory M Bf Rn Rw Ow)
    (rowsLaw : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {s marked : Tcp M Bf Rn Rw Ow} {n : Usize} {token : U128}
    (hcnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n)
    (hwait : (tcpTakes mem).LayerInst.waiting_for_v6 s token = ok marked) :
    retryBurst mem marked = retryBurst mem s ∧ tailHead mem marked = tailHead mem s ∧
      tcpEgressWork mem marked = tcpEgressWork mem s := by
  change Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.waiting_for_v6
    mem s token = ok marked at hwait
  unfold Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.waiting_for_v6 at hwait
  cases hprep : s.prepared with
  | Nothing | Reset =>
    rw [hprep] at hwait
    obtain rfl := Library.ok_inj hwait
    exact ⟨rfl, rfl, rfl⟩
  | Row slot =>
    rw [hprep] at hwait
    dsimp only at hwait
    obtain ⟨o, back, hread, hmut⟩ := rowsLaw.1 s.rows slot
    rw [hmut, bind_ok] at hwait
    simp only [uncurry_apply_pair] at hwait
    cases o with
    | none =>
      have hsame := rowsLaw.2.2.2 s.rows slot back hmut
      obtain rfl := Library.ok_inj hwait
      have hEq : { s with rows := back none, prepared := Prepared.Row slot } = s := by
        rw [hsame, ← hprep]
      rw [hEq]
      exact ⟨rfl, rfl, rfl⟩
    | some row =>
      have hEqM := Library.ok_inj hwait
      have hlt : slot.val < n.val := by
        by_contra hge
        have hnone := rowsLaw.2.2.1 s.rows n slot hcnt (by scalar_tac)
        have hEq := Library.ok_inj (hnone.symm.trans hread)
        cases hEq
      let row' : conn.Conn Bf Rn := { row with incarnation.wait_v6 := token }
      have hwrote := rowsLaw.2.1 s.rows slot row back hmut row'
      have hshape : marked = { s with rows := back (some row') } := by
        rw [← hEqM, ← hprep]
      have hshape' : marked = { s with rows := marked.rows } := by rw [hshape]
      exact tcpEgressWork_eq_of_wait_v6_row mem (token := token) hshape' hcnt
        (by rw [hshape]; exact hwrote.1.trans hcnt) hlt hread
        (by rw [hshape, hwrote.2 slot]; simp [row'])
        (fun j hj => by rw [hshape, hwrote.2 j]; simp [hj])

section WithInv

variable {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpProtoSpec.HostCalls.TcpHostConfig} {key : Std.Array U8 32#usize}
  {cookieKey : Option TcpCookieKey} {deviceMtu : U32}

private theorem tcp_prepare_inv {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {o : Option (fictionet_core.layer.Header Rd)}
    (rel : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (hprep : (tcpTakes mem).LayerInst.prepare s now = ok (o, s')) :
    ∃ es, TcpTopInvPlus mem laws config key cookieKey deviceMtu s' (l ++ es) h := by
  have hm := TcpLayerTopAssemblyDischarges.tcp_meets_rfc_plus (cookieKey := cookieKey)
    (deviceMtu := deviceMtu) mem laws.buf laws.runs laws.rows laws.owed config key
  obtain ⟨o', s'', es, e', rel', _⟩ := hm.prepare now rel
  rw [hprep] at e'
  simp only [ok.injEq, Prod.mk.injEq] at e'
  obtain ⟨rfl, rfl⟩ := e'
  exact ⟨es, rel'⟩

/-- Idle `Tcp.prepare = none` preserves `TcpLive` and never increases `tcpEgressWork`. -/
theorem tcp_prepare_none_egressWork_le {s s' : Tcp M Bf Rn Rw Ow} {now : U64}
    (live : TcpLive mem laws config key cookieKey deviceMtu s)
    (hprep : (tcpTakes mem).LayerInst.prepare s now = ok (none, s')) :
    tcpEgressWork mem s' ≤ tcpEgressWork mem s ∧
      TcpLive mem laws config key cookieKey deviceMtu s' := by
  obtain ⟨l, h, rel⟩ := live
  obtain ⟨es, rel'⟩ := tcp_prepare_inv rel hprep
  refine ⟨?_, ⟨l ++ es, h, rel'⟩⟩
  change Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem s now =
    ok (none, s') at hprep
  unfold Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare at hprep
  obtain ⟨⟨o, s₁⟩, hcl, rest⟩ := Library.bind_ok_inv hprep
  simp only [uncurry_apply_pair] at rest
  obtain ⟨_, _, hRows, _, _⟩ := rel.toRel.witness
  obtain ⟨n, hcnt, _⟩ := hRows.count_ok
  have hw := choose_len_work_le mem laws s s₁ now n o hcnt rel.clock_inv.deferred_clock
    (fun _ _ hi hr => TcpLayerTopTimersQuiet.quietRowWf_of_rel rel.toRel ⟨n, hcnt, hi, hr⟩)
    rel.clock_inv.clock_lt_far hcl
  cases o with
  | none =>
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj rest)
    exact tcpEgressWork_le_of_workLe mem hw
  | some len =>
    cases hp : s₁.prepared with
    | Nothing =>
      rw [hp] at rest
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj rest)
      exact tcpEgressWork_le_of_workLe mem hw
    | Reset =>
      rw [hp] at rest
      obtain ⟨_, _, rest⟩ := Library.bind_ok_inv rest
      obtain ⟨_, _, rest⟩ := Library.bind_ok_inv rest
      obtain ⟨_, _, rest⟩ := Library.bind_ok_inv rest
      cases (Prod.mk.inj (Library.ok_inj rest)).1
    | Row at_ =>
      rw [hp] at rest
      obtain ⟨orow, _, rest⟩ := Library.bind_ok_inv rest
      cases orow with
      | none =>
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj rest)
        exact tcpEgressWork_le_of_workLe mem hw
      | some row =>
        obtain ⟨_, _, rest⟩ := Library.bind_ok_inv rest
        obtain ⟨_, _, rest⟩ := Library.bind_ok_inv rest
        obtain ⟨_, _, rest⟩ := Library.bind_ok_inv rest
        cases (Prod.mk.inj (Library.ok_inj rest)).1

/-- A prepared offer (`Tcp.prepare = some`) preserves `TcpLive` and never increases `tcpEgressWork`. -/
theorem tcp_prepare_some_egressWork_le {s s₁ : Tcp M Bf Rn Rw Ow} {now : U64}
    {hd : fictionet_core.layer.Header Rd}
    (live : TcpLive mem laws config key cookieKey deviceMtu s)
    (hprep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s₁)) :
    tcpEgressWork mem s₁ ≤ tcpEgressWork mem s ∧
      TcpLive mem laws config key cookieKey deviceMtu s₁ := by
  obtain ⟨l, h, rel⟩ := live
  obtain ⟨es, rel₁⟩ := tcp_prepare_inv rel hprep
  exact ⟨tcpEgressWork_le_of_workLe mem (prepare_work_le mem rel hprep), ⟨l ++ es, h, rel₁⟩⟩

/-- `Tcp.prepare` followed by `Tcp.emit` strictly lowers `tcpEgressWork` and preserves `TcpLive`. -/
theorem tcp_emit_egressWork_lt {s s₁ s' : Tcp M Bf Rn Rw Ow} {now : U64}
    {hd : fictionet_core.layer.Header Rd} {out out' : Slice U8}
    (live : TcpLive mem laws config key cookieKey deviceMtu s)
    (hprep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s₁))
    (hlen : out.length = hd.len.val)
    (hemit : (tcpTakes mem).LayerInst.emit s₁ now out = ok (s', out')) :
    tcpEgressWork mem s' < tcpEgressWork mem s ∧
      TcpLive mem laws config key cookieKey deviceMtu s' := by
  obtain ⟨l, h, rel⟩ := live
  obtain ⟨es, rel₁⟩ := tcp_prepare_inv rel hprep
  have hm := TcpLayerTopAssemblyDischarges.tcp_meets_rfc_plus (cookieKey := cookieKey)
    (deviceMtu := deviceMtu) mem laws.buf laws.runs laws.rows laws.owed config key
  have hkeep := keepsStep_of_meetsRfc hm ⟨l, h, rel⟩ (.emit hprep hlen hemit)
  exact ⟨tcpEgressWork_lt_of_burst mem
    (TcpLayerTopTimersBurstHost.prepare_emit_burst_lt now hd out out' rel.toRel hprep rel₁
      hlen hemit), hkeep⟩

/-- `Tcp.prepare` followed by `Tcp.unsent` strictly lowers `tcpEgressWork` and preserves `TcpLive`. -/
theorem tcp_unsent_egressWork_lt {s s₁ s' : Tcp M Bf Rn Rw Ow} {now : U64}
    {hd : fictionet_core.layer.Header Rd} {f : fictionet_interface_datagrams.SendRefusal}
    (live : TcpLive mem laws config key cookieKey deviceMtu s)
    (hprep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s₁))
    (hunsent : (tcpTakes mem).LayerInst.unsent s₁ now f = ok s') :
    tcpEgressWork mem s' < tcpEgressWork mem s ∧
      TcpLive mem laws config key cookieKey deviceMtu s' := by
  obtain ⟨l, h, rel⟩ := live
  obtain ⟨es, rel₁⟩ := tcp_prepare_inv rel hprep
  have hm := TcpLayerTopAssemblyDischarges.tcp_meets_rfc_plus (cookieKey := cookieKey)
    (deviceMtu := deviceMtu) mem laws.buf laws.runs laws.rows laws.owed config key
  have hkeep := keepsStep_of_meetsRfc hm ⟨l, h, rel⟩ (.unsent hprep hunsent)
  exact ⟨(unsent_workLt now rel hprep rel₁ hunsent).elim (tcpEgressWork_lt_of_burst mem)
    fun ⟨le, lt⟩ => tcpEgressWork_lt_of_tailHead mem le lt, hkeep⟩

/-- `Tcp.prepare` followed by `Tcp.deferred` strictly lowers `tcpEgressWork` and preserves `TcpLive`,
covering both normal deferrals and head-reset drops at the clock ceiling. -/
theorem tcp_deferred_egressWork_lt {s s₁ s' : Tcp M Bf Rn Rw Ow} {now : U64}
    {hd : fictionet_core.layer.Header Rd}
    (live : TcpLive mem laws config key cookieKey deviceMtu s)
    (hprep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s₁))
    (hdef : (tcpTakes mem).LayerInst.deferred s₁ now = ok s') :
    tcpEgressWork mem s' < tcpEgressWork mem s ∧
      TcpLive mem laws config key cookieKey deviceMtu s' := by
  obtain ⟨l, h, rel⟩ := live
  have hm := TcpLayerTopAssemblyDischarges.tcp_meets_rfc_plus (cookieKey := cookieKey)
    (deviceMtu := deviceMtu) mem laws.buf laws.runs laws.rows laws.owed config key
  have hkeep := keepsStep_of_meetsRfc hm ⟨l, h, rel⟩ (.deferred hprep hdef)
  refine ⟨?_, hkeep⟩
  by_cases ceil : s₁.prepared = .Reset ∧ ¬ (effNow s₁ now).val < seq.FAR.val - 1
  · have same := deferred_eq_unsent_ceiling (mem := mem) (now := now)
      fictionet_interface_datagrams.SendRefusal.Arguments ceil.1 ceil.2
    exact (tcp_unsent_egressWork_lt ⟨l, h, rel⟩ hprep (same ▸ hdef)).1
  · have below : s₁.prepared = .Reset → (effNow s₁ now).val < seq.FAR.val - 1 :=
      fun hr => by by_contra hn; exact ceil ⟨hr, hn⟩
    have hp := prepare_work_le mem rel hprep
    obtain ⟨es, rel₁⟩ := tcp_prepare_inv rel hprep
    rcases deferred_move_work_lt now rel hprep rel₁ (.inl rfl) hdef below with h1 | ⟨h1, t1⟩
    · exact tcpEgressWork_lt_of_burst mem (lt_of_lt_of_le h1 (WorkLe.le mem hp))
    · rcases hp with h2 | ⟨h2, t2⟩
      · exact tcpEgressWork_lt_of_burst mem (lt_of_le_of_lt h1 h2)
      · exact tcpEgressWork_lt_of_tailHead mem (h1.trans h2) (lt_of_lt_of_le t1 t2)

/-- `Tcp.prepare` followed by `Tcp.waiting_for_v6` and `Tcp.deferred` (Ethernet IPv6
link wait in `defer_tcp_eth`) strictly lowers `tcpEgressWork` and preserves `TcpLive`. -/
theorem tcp_waiting_v6_deferred_egressWork_lt {s s₁ marked s' : Tcp M Bf Rn Rw Ow}
    {now : U64} {token : U128} {hd : fictionet_core.layer.Header Rd}
    (live : TcpLive mem laws config key cookieKey deviceMtu s)
    (hprep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s₁))
    (hwait : (tcpTakes mem).LayerInst.waiting_for_v6 s₁ token = ok marked)
    (hdef : (tcpTakes mem).LayerInst.deferred marked now = ok s') :
    tcpEgressWork mem s' < tcpEgressWork mem s ∧
      TcpLive mem laws config key cookieKey deviceMtu s' := by
  obtain ⟨l, h, rel⟩ := live
  cases hp : s₁.prepared with
  | Nothing | Reset =>
    have hEq : marked = s₁ := by
      change Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.waiting_for_v6
        mem s₁ token = ok marked at hwait
      unfold Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.waiting_for_v6 at hwait
      rw [hp] at hwait
      exact (Library.ok_inj hwait).symm
    subst hEq
    exact tcp_deferred_egressWork_lt ⟨l, h, rel⟩ hprep hdef
  | Row ridx =>
    obtain ⟨es, rel₁⟩ := tcp_prepare_inv rel hprep
    obtain ⟨marked', deferred', trace, hwait', hdef', _, hkept', _, _, _⟩ :=
      TcpLayerTopJoin.timerRowWaiting_plus token rel hprep hp rel₁ rel₁
    have hmEq : marked' = marked := Library.ok_inj (hwait'.symm.trans hwait)
    subst marked'
    have hdEq : deferred' = s' := Library.ok_inj (hdef'.symm.trans hdef)
    subst deferred'
    refine ⟨?_, ⟨(l ++ es) ++ trace, h ++ [.deferred (callTime now)], hkept'⟩⟩
    rcases deferred_move_work_lt now rel hprep rel₁ (.inr ⟨token, hwait⟩) hdef
      (fun reset => by rw [hp] at reset; cases reset) with h1 | ⟨h1, t1⟩
    · exact tcpEgressWork_lt_of_burst mem (lt_of_lt_of_le h1 (WorkLe.le mem (prepare_work_le mem rel hprep)))
    · rcases prepare_work_le mem rel hprep with h2 | ⟨h2, t2⟩
      · exact tcpEgressWork_lt_of_burst mem (lt_of_le_of_lt h1 h2)
      · exact tcpEgressWork_lt_of_tailHead mem (h1.trans h2) (lt_of_lt_of_le t1 t2)

end WithInv

end TcpEgressCore

#print axioms tailHead_lt
#print axioms tcpEgressWork_le_of_workLe
#print axioms tcpEgressWork_lt_of_burst
#print axioms tcpEgressWork_lt_of_tailHead
#print axioms tcpEgressWork_eq_of_wait_v6_row
#print axioms tcp_waiting_v6_preserves_egressWork
#print axioms tcp_prepare_none_egressWork_le
#print axioms tcp_prepare_some_egressWork_le
#print axioms tcp_emit_egressWork_lt
#print axioms tcp_unsent_egressWork_lt
#print axioms tcp_deferred_egressWork_lt
#print axioms tcp_waiting_v6_deferred_egressWork_lt

end StackGlue.Poll
