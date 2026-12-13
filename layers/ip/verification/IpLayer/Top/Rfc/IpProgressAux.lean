import IpLayer.Top.Rfc.IpRelClose
import IpLayer.Top.Rfc.IpReadingBridge
import IpLayer.Top.Rfc.IpRelDeferred
import IpLayer.Effect.Ip.Deferred
import IpLayer.Lemmas.FitAfterAge
import IpLayer.Effect.Ip.Wake
import IpLayer.Step.DropTo
import IpLayer.Lemmas.SpecFields.HostState
import IpLayer.Step.Expire
import IpLayer.Step.Prepare
import IpLayer.Step.V4.Arrive
import IpLayer.Step.V6.Arrive
import IpLayer.Top.Rfc.HeldThenV6Entries
import IpLayer.Step.NoHangs.Burst
import IpLayer.Step.NoHangs.Prepare
import IpLayer.Lemmas.SpecFields.HostStep

/-! # Progress of the IP layer against `rfc/ip` (`Whole.whole`)

This file: `ip_progress_aux`, the progress half of the `IpRelCore` refinement proof. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerReassemble
open IpLayerSend IpLayerV4 IpLayerV6 IpLayerExpire
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
open scoped Classical

/-! ## Universal `IpRelCore` refinement proof -/

private def earlier (a b : U64) : U64 := if a.val < b.val then a else b

private theorem earlier_val (a b : U64) : (earlier a b).val = min a.val b.val := by
  unfold earlier
  split <;> omega

private theorem waiting_wake_value (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (deadline w : U64)
    (run : IpEffect.WakeAt mem s deadline = ok w) :
    w.val = min (IpEffect.identificationWake s.host.ident4_wake)
      (min s.host.want_wake.val (min s.reasm.earliest.val deadline.val)) := by
  obtain ⟨ident, gotIdent, value⟩ := IpEffect.identification_wake_effect mem s.host
  change (do
    let ident ← Host.identification_wake mem s.host
    ok (earlier ident (earlier s.host.want_wake (earlier s.reasm.earliest deadline)))) = ok w at run
  rw [gotIdent, Std.bind_ok] at run
  rw [← Library.ok_inj run, earlier_val, earlier_val, earlier_val, value]

theorem wake_after_deferral_val (clock : U64) (live : clock.val < U64.max - 1) :
    (IpEffect.wakeRetryAt clock none).val = clock.val + 1 := by
  rw [IpEffect.wakeRetryAt, Machines.callNow_val, core.num.U64.saturating_add_val_eq]
  have one : (1#u64 : U64).val = 1 := rfl
  have maxSame : UScalar.max .U64 = U64.max := by simp [U64.max, U64.numBits]
  rw [one, maxSame]
  omega

/-- The wake deadline for the waiting front message, with the clock maximum
used when the queue is empty or waits for lower progress. -/
def frontDeadline (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : U64 :=
  if s.host.icmp.len = 0#usize then core.num.U64.MAX else IpEffect.wakeRetryAt s.deferred_at (s.retry.map Prod.snd)

theorem wake_after_prepare
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (now w : U64)
    (owed : Owes mem s.host.icmp q.owed)
    (deferred : q.owed ≠ [] → DeferredNow s now)
    (clock : max (Machines.callNow now).val s.host.now.val < U64.max - 1)
    (retryWait : ∀ hd hop retry,
      icmp.Icmp.front mem s.host.icmp = ok (some hd) → s.retry = some (hop, retry) →
        addrOf hop = addrOf hd.requested.next_hop ∧ RetryPending s now retry)
    (run : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wake mem s = ok w) :
    w.val = min (IpEffect.identificationWake s.host.ident4_wake)
      (min s.host.want_wake.val (min s.reasm.earliest.val (frontDeadline s).val)) ∧
    max (Machines.callNow now).val s.host.now.val < (frontDeadline s).val := by
  have maxVal : core.num.U64.MAX.val = U64.max := by
    simp [core.num.U64.MAX, U64.max, U64.numBits]
    rfl
  rw [IpEffect.ip_wake_exact] at run
  unfold IpEffect.ipWake at run
  by_cases empty : s.host.icmp.len = 0#usize
  · obtain ⟨ident, gotIdent, value⟩ := IpEffect.identification_wake_effect mem s.host
    simp only [empty, ↓reduceIte] at run
    change (do
      let ident ← Host.identification_wake mem s.host
      ok (earlier ident (earlier s.host.want_wake s.reasm.earliest))) = ok w at run
    rw [gotIdent, Std.bind_ok] at run
    have limit : s.reasm.earliest.val ≤ U64.max := by scalar_tac
    constructor
    · rw [← Library.ok_inj run, earlier_val, earlier_val, value]
      simp only [frontDeadline, empty, ↓reduceIte, maxVal, Nat.min_eq_left limit]
    · simp only [frontDeadline, empty, ↓reduceIte, maxVal]
      omega
  · simp only [empty, ↓reduceIte, frontDeadline] at run ⊢
    have nonempty : q.owed ≠ [] := by
      intro nil
      have size := owed.frames_len
      rw [nil] at size
      exact empty (UScalar.eq_of_val_eq size.symm)
    cases retryNow : s.retry with
    | none =>
      have blocked : s.deferred_at.val = max (Machines.callNow now).val s.host.now.val := by
        simpa [DeferredNow, retryNow] using deferred nonempty
      have valid : ¬ (s.deferred_at = core.num.U64.MAX ∨ s.deferred_at < s.host.now) := by
        rw [not_or]
        refine ⟨?_, by scalar_tac⟩
        intro eq
        rw [eq, maxVal] at blocked
        omega
      simp only [retryNow, valid, ↓reduceIte, Option.map_none] at run ⊢
      refine ⟨waiting_wake_value mem s _ w run, ?_⟩
      rw [wake_after_deferral_val _ (by omega), blocked]
      omega
    | some current =>
      obtain ⟨hop, retry⟩ := current
      obtain ⟨front, frontRun, _, frontSome⟩ := front_spec mem s.host.icmp q.owed owed
      cases eqOwed : q.owed with
      | nil => exact False.elim (nonempty eqOwed)
      | cons f rest =>
        obtain ⟨hd, hdEq, _⟩ := frontSome f rest eqOwed
        subst front
        obtain ⟨same, pending⟩ := retryWait hd hop retry frontRun retryNow
        have hopRead : icmp.same_hop hop hd.requested.next_hop = ok true := by
          simp [IpLayerDropTo.same_hop_spec, same]
        simp only [retryNow, frontRun, Std.bind_ok, hopRead, ↓reduceIte, Option.map_some] at run ⊢
        refine ⟨waiting_wake_value mem s _ w run, ?_⟩
        cases retry with
        | At target => exact pending
        | OnLowerProgress =>
          simp only [IpEffect.wakeRetryAt, maxVal]
          omega

/-- A finite wake at the front's own retry deadline cannot leave the old
retry waiting through a preparation that returned no header. -/
theorem front_deadline_leaves_empty
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s next : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q after : Whole.State)
    (now w : U64)
    (before : Owes mem s.host.icmp q.owed)
    (later : Owes mem next.host.icmp after.owed)
    (deferred : q.owed ≠ [] → DeferredNow s now)
    (clock : max (Machines.callNow now).val s.host.now.val < U64.max - 1)
    (chosen : (frontDeadline s).val = w.val)
    (finite : w.val < U64.max)
    (keptDeferral : next.deferred_at = s.deferred_at)
    (keptRetry : next.retry = s.retry)
    (retryWait : ∀ hd hop retry,
      icmp.Icmp.front mem next.host.icmp = ok (some hd) → next.retry = some (hop, retry) →
        addrOf hop = addrOf hd.requested.next_hop ∧ RetryPending next w retry)
    (emptyWhenReady : ¬ DeferredNow next w → after.owed = []) :
    after.owed = [] := by
  have maxVal : core.num.U64.MAX.val = U64.max := by
    simp [core.num.U64.MAX, U64.max, U64.numBits]
    rfl
  by_cases empty : s.host.icmp.len = 0#usize
  · simp only [frontDeadline, empty, ↓reduceIte, maxVal] at chosen
    omega
  · have nonempty : q.owed ≠ [] := by
      intro nil
      have size := before.frames_len
      rw [nil] at size
      exact empty (UScalar.eq_of_val_eq size.symm)
    have wakeTime : (Machines.callNow w).val = w.val := by
      rw [Machines.callNow_val, Nat.min_eq_left]
      omega
    simp only [frontDeadline, empty, ↓reduceIte] at chosen
    cases retryNow : s.retry with
    | none =>
      have blocked : s.deferred_at.val = max (Machines.callNow now).val s.host.now.val := by
        simpa [DeferredNow, retryNow] using deferred nonempty
      simp only [retryNow, Option.map_none] at chosen
      rw [wake_after_deferral_val _ (by omega)] at chosen
      apply emptyWhenReady
      simp only [DeferredNow, keptRetry, retryNow, ne_eq, not_true_eq_false, false_or, keptDeferral, wakeTime]
      omega
    | some pair =>
      obtain ⟨hop, retry⟩ := pair
      cases retry with
      | OnLowerProgress =>
        simp only [retryNow, Option.map_some, IpEffect.wakeRetryAt, maxVal] at chosen
        omega
      | At deadline =>
        simp only [retryNow, Option.map_some, IpEffect.wakeRetryAt] at chosen
        obtain ⟨front, frontRun, _, frontSome⟩ := front_spec mem next.host.icmp after.owed later
        cases hAfter : after.owed with
        | nil => rfl
        | cons f rest =>
          obtain ⟨hd, hdEq, _⟩ := frontSome f rest hAfter
          subst front
          have wait := (retryWait hd hop (.At deadline) frontRun (keptRetry.trans retryNow)).2
          simp only [RetryPending, wakeTime] at wait
          omega

private theorem pull_nothing_state
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s out : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64)
    (run : (Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused mem).pull s now = ok (.Nothing, out)) :
    out = s := by
  change Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.pull mem s now = _ at run
  rw [pull_spec] at run
  exact (Prod.mk.inj (Library.ok_inj run)).2.symm

private theorem pull_cannot_take
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s out : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64)
    (run : (Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused mem).pull s now = ok (.Taken, out)) : False := by
  change Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.pull mem s now = _ at run
  rw [pull_spec] at run
  cases (Prod.mk.inj (Library.ok_inj run)).1

theorem ip_progress_aux
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (H : Whole.Hosts)
    (c₀ : Config) (e4 : List Cidr4) (g4 : List U32) (g6 : List U128)
    {ct : Whole.State → Prop} (hto_half0 : c₀.reassembly_timeout_ms.val ≤ U64.max / 2) :
    let m := Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused mem
    let r := Whole.whole H ipChoices
    let Rel := IpRelHosts mem H c₀ e4 g4 g6 ct
    ∃ (rank burst : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 → Nat),
      (∀ {s l h} (now : U64) s', Rel s l h → m.pull s now = ok (.Taken, s') → rank s' < rank s) ∧
      (∀ {s l h} (now : U64) s', Rel s l h → m.pull s now = ok (.Nothing, s') → rank s' ≤ rank s) ∧
      (∀ {s l h} (now : U64) s', Rel s l h → m.LayerInst.prepare s now = ok (none, s') → rank s' ≤ rank s) ∧
      (∀ {s l h} (now : U64) s' s'' (w : U64),
        Rel s l h → m.LayerInst.prepare s now = ok (none, s') →
        m.pull s' now = ok (.Nothing, s'') →
        m.LayerInst.wake s' = ok w → w.val ≠ U64.max → r.clock l now < U64.max / 2 →
        r.clock l now < w.val ∧
          ∃ o'' s3, m.LayerInst.prepare s' w = ok (o'', s3) ∧
            (o''.isSome = true ∨ (∃ x s4, m.pull s3 w = ok (.Up x, s4)) ∨
              (∃ w'' s4, m.LayerInst.wake s3 = ok w'' ∧ w''.val = U64.max ∧
                m.pull s3 w = ok (.Nothing, s4)) ∨
              rank s3 < rank s')) ∧
      (∀ {s l h} (now : U64) hd s' out s'' out',
        Rel s l h → m.LayerInst.prepare s now = ok (some hd, s') →
        out.length = hd.len.val → m.LayerInst.emit s' now out = ok (s'', out') →
        burst s'' < burst s) ∧
      (∀ {s l h} (now : U64) hd s' f s'',
        Rel s l h → m.LayerInst.prepare s now = ok (some hd, s') →
        m.LayerInst.unsent s' now f = ok s'' →
        burst s'' < burst s) := by
  intro m r Rel
  have hmax64 : core.num.U64.MAX.val = U64.max := by
    simp [core.num.U64.MAX, U64.max, U64.numBits]; rfl
  refine ⟨ipRank mem, ipBurst mem, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s l h now s' _ hpull
    exact False.elim (pull_cannot_take mem s s' now hpull)
  · intro s l h now s' _ hpull
    rw [pull_nothing_state mem s s' now hpull]
  · -- (2b) `prepare = none` never increases `ipRank`
    intro s l h now s' hrel hprep
    dsimp only [m] at hprep
    obtain ⟨c, e6, -, q, hrq⟩ := hrel
    have hrunC := hrq.runs
    have hrun := hrq.runsInit
    have hinv := hrq.inv
    have hinv6 := hrq.v6_entries
    obtain ⟨_, ag, ds, es, hp⟩ :=
      ip_prepare_spec_at mem c e4 e6 g4 g6 s q now hinv hinv6 (hinv.unfinished hrun) hprep
    exact hp.rank_le
  · -- (3) finite wake `w ≠ U64.max` with `r.clock l now < U64.max / 2`
    intro s l h now s' s'' w hrel hprep heldPull hwake hw_ne_max hclk_half
    dsimp only [m] at hprep hwake
    obtain ⟨c, e6, hc, q, hrq⟩ := hrel
    have hto_half : c.reassembly_timeout_ms.val ≤ U64.max / 2 := by
      unfold GatewayOf at hc; rw [hc]; exact hto_half0
    clear hc
    have hrunC := hrq.runs
    have hrun := hrq.runsInit
    have hinv := hrq.inv
    have hinv6 := hrq.v6_entries
    have hnow_eq := hrq.now_eq
    have hclk : r.clock l now = max (min now.val (U64.max - 1)) s.host.now.val := by
      simp only [Machines.Rfc.clock, Machines.callTime, r, hnow_eq]
    have hclk_lt_m1 : max (min now.val (U64.max - 1)) s.host.now.val < U64.max - 1 := by
      have h64 : 2 ≤ U64.max := by simp [U64.max, U64.numBits]
      omega
    obtain ⟨q1, ag, ds, es, hp⟩ :=
      ip_prepare_spec_at mem c e4 e6 g4 g6 s q now hinv hinv6 (hinv.unfinished hrun) hprep
    have hinv1 := hp.inv
    have hinv6_1 := hp.v6_inv
    have hww1_ne0 := hp.want_ne_zero
    have hww1_gt := hp.want_gt
    have hnow_nil := hp.now_idle
    have hnow_cons := hp.now_moved
    have hearl1 := hp.earliest_gt
    have hruns1 := hp.runs
    have hio1 := hp.silent
    have hs'_now_le : s'.host.now.val ≤ r.clock l now := by
      by_cases hde : ag = [] ∧ ds = [] ∧ es = []
      · rw [hnow_nil hde.1 hde.2.1 hde.2.2, hclk]; exact Nat.le_max_right _ _
      · rw [hnow_cons (by
          by_cases h0 : ag = []
          · by_cases h1 : ds = []
            · exact Or.inr (Or.inr (fun h2 => hde ⟨h0, h1, h2⟩))
            · exact Or.inr (Or.inl h1)
          · exact Or.inl h0), hclk]
    have hs_now_le : s.host.now.val ≤ s'.host.now.val := by
      by_cases hde : ag = [] ∧ ds = [] ∧ es = []
      · rw [hnow_nil hde.1 hde.2.1 hde.2.2]
      · rw [hnow_cons (by
          by_cases h0 : ag = []
          · by_cases h1 : ds = []
            · exact Or.inr (Or.inr (fun h2 => hde ⟨h0, h1, h2⟩))
            · exact Or.inr (Or.inl h1)
          · exact Or.inl h0)]
        exact Nat.le_max_right _ _
    have hww1_lt : r.clock l now < s'.host.want_wake.val := by
      rw [hclk]; exact hww1_gt hclk_lt_m1
    have hearl1_lt : r.clock l now < s'.reasm.earliest.val := by
      rw [hclk]; exact hearl1 hclk_lt_m1
    have hlen1_iff : q1.owed = [] ↔ s'.host.icmp.len.val = 0 := by
      have := hinv1.owed.frames_len; rw [← this]; exact List.length_eq_zero_iff.symm
    have nudgeClock : max (Machines.callNow now).val s'.host.now.val = r.clock l now := by
      rw [hclk, Machines.callNow_val]
      omega
    have hdef_clock : q1.owed ≠ [] → DeferredNow s' now := by
      intro hne
      by_contra ready
      exact hne (hp.none_owed_nil rfl ready)
    obtain ⟨wakeMin, deadlineFuture⟩ := wake_after_prepare mem s' q1 now w hinv1.owed
      hdef_clock (by rw [nudgeClock, hclk]; exact hclk_lt_m1) hp.retry_wait hwake
    rw [nudgeClock] at deadlineFuture
    have hid_gt := hp.id_wake_gt hclk_lt_m1 le_rfl
    rw [← hclk] at hid_gt
    have hw_gt : r.clock l now < w.val := by rw [wakeMin]; omega
    have hmax_w : max (min w.val (U64.max - 1)) s'.host.now.val = w.val := by
      have h1 : w.val ≤ U64.max := by scalar_tac
      omega
    have hw_lt_max : w.val < U64.max := by
      have h1 : w.val ≤ U64.max := by scalar_tac
      omega
    obtain ⟨hrun1C, -⟩ := runs_append_steps hrunC hrq.host hruns1
      (fun e he => Whole.not_reconfig_of_below_nil (H := H) (ch := ipChoices) (hio1 e he).1)
    have hrun1 := runs_start_imp (fun _ h => h.1) hrun1C
    have hlat1_le : r.latest (l ++ (ag ++ ds.map (Whole.Ev.outTooBig (max (min now.val (U64.max - 1)) s.host.now.val)) ++ es)) ≤
        r.clock l now := by
      rw [latest_append]
      cases hes : ag ++ ds.map (Whole.Ev.outTooBig (max (min now.val (U64.max - 1)) s.host.now.val)) ++ es with
      | nil => simp [Machines.Rfc.latest, Machines.Rfc.clock, Machines.callTime]
      | cons e0 rest =>
        rw [latest_all_some r (e0 :: rest) (max (min now.val (U64.max - 1)) s.host.now.val)
          (fun e he => (hio1 e (by rw [hes]; exact he)).2.2.2.2) (List.cons_ne_nil _ _)]
        simp only [Machines.Rfc.clock, Machines.callTime, r, hnow_eq]; omega
    have hdl_lt : ∀ kr ∈ q1.reasm, kr.2.first + timeout (hostOf c e4 e6 g4 g6) kr.1 < U64.max := by
      intro kr hkr
      have hfirst_le : kr.2.first ≤ r.latest (l ++ (ag ++ ds.map (Whole.Ev.outTooBig (max (min now.val (U64.max - 1)) s.host.now.val)) ++ es)) :=
        runs_reasm_first_le_latest H ipChoices hrun1 kr hkr
      have hto_le : timeout (hostOf c e4 e6 g4 g6) kr.1 ≤ U64.max / 2 := by
        cases kr.1 with
        | v4 _ _ _ _ =>
          simp only [timeout, hostOf, RfcFormIpReading.ipHostOf]
          have h2 : 1 ≤ U64.max / 2 := by simp [U64.max, U64.numBits]
          omega
        | v6 _ _ _ =>
          simp only [timeout]
          have h60k : 60000 ≤ U64.max / 2 := by simp [U64.max, U64.numBits]
          exact h60k
      omega
    obtain ⟨P⟩ := ip_prepare_out mem c e4 e6 g4 g6 s' q1 w hinv1 hinv6_1 (hinv1.unfinished hrun1)
    have hid3 := P.post.id_weight_le
    have hww3_wt := P.post.want_weight
    have hww3_clr := P.post.want_clear
    have hact3 := P.post.active_eq
    have hprog3 := P.post.progress
    have hlen3 := P.post.owed_len_le
    cases ho : P.o with
    | some hd =>
      exact ⟨hw_gt, P.o, P.s', P.post.prepare_eq, Or.inl (by rw [ho]; rfl)⟩
    | none =>
    refine ⟨hw_gt, P.o, P.s', P.post.prepare_eq, Or.inr (Or.inr (Or.inr ?_))⟩
    by_cases due : IpEffect.identificationWake s'.host.ident4_wake ≤ w.val
    · have bound := hinv1.ident4Deadline
      have mdlBound : (hostOf c e4 e6 g4 g6).mdl ≤ U64.max / 2 := by
        change max 120000 (max 1 c.reassembly_timeout_ms.val) ≤ U64.max / 2
        have : 120000 ≤ U64.max / 2 := by simp [U64.max, U64.numBits]
        omega
      have raw : s'.host.ident4_wake.val < U64.max := by omega
      have real : identificationDue s'.host (callNow w) := by
        unfold identificationDue
        rw [callNow_val, hmax_w]
        unfold IpEffect.identificationWake at due
        split_ifs at due <;> omega
      have := P.post.id_weight_lt real
      unfold ipRank
      omega
    by_cases hearl_le : s'.reasm.earliest.val ≤ w.val
    · have hact_lt : activeSlots mem P.s' < activeSlots mem s' :=
        hprog3 (by rw [hmax_w]; exact hearl_le) (by rw [hmax_w]; exact hw_lt_max)
          (Or.inr hdl_lt)
      unfold ipRank
      omega
    by_cases hWant : s'.host.want_wake.val ≤ w.val
    · have hww_eq_w : s'.host.want_wake.val = w.val := by omega
      have hww_ne_max : s'.host.want_wake ≠ core.num.U64.MAX := by
        intro h
        have := congrArg UScalar.val h
        rw [hmax64] at this
        omega
      have hs3_max : P.s'.host.want_wake = core.num.U64.MAX :=
        hww3_clr hww1_ne0 hww_ne_max (by rw [hmax_w, hww_eq_w])
      have hwt_lt : wantWeight P.s'.host.want_wake < wantWeight s'.host.want_wake := by
        unfold wantWeight
        have hmax_ne0 : core.num.U64.MAX ≠ 0#u64 := by decide
        simp [hs3_max, hmax_ne0, hww1_ne0, hww_ne_max]
      unfold ipRank
      omega
    · have frontDue : (frontDeadline s').val = w.val := by omega
      have unchanged := P.post.deferral.resolve_right (fun cleared => cleared.2.2.2 ho)
      have hq3 : P.q'.owed = [] := front_deadline_leaves_empty mem s' P.s' q1 P.q' now w
        hinv1.owed P.post.inv.owed hdef_clock (by rw [nudgeClock, hclk]; exact hclk_lt_m1)
        frontDue hw_lt_max unchanged.1 unchanged.2 P.post.retry_wait (P.post.none_owed_nil ho)
      have hlen3z : P.s'.host.icmp.len.val = 0 := by
        have size := P.post.inv.owed.frames_len
        rw [hq3] at size
        simpa using size.symm
      have hlen0 : s'.host.icmp.len.val ≠ 0 := by
        intro zero
        have empty : s'.host.icmp.len = 0#usize := UScalar.eq_of_val_eq zero
        simp only [frontDeadline, empty, ↓reduceIte, hmax64] at frontDue
        omega
      unfold ipRank
      omega
  · -- (4a) `emit` strictly decreases `ipBurst` (`IpLayerNoHangs.emit_burst_lt`)
    intro s l h now hd s' out s'' out' hrel hprep hout_len hemit
    dsimp only [m] at hprep hemit
    obtain ⟨c, e6, -, q, hrq⟩ := hrel
    exact IpLayerNoHangs.emit_burst_lt mem hrq hprep hout_len hemit
  · -- (4b) `unsent` strictly decreases `ipBurst` (`IpLayerNoHangs.unsent_burst_lt`)
    intro s l h now hd s' why s'' hrel hprep hunsent
    dsimp only [m] at hprep hunsent
    obtain ⟨c, e6, -, q, hrq⟩ := hrel
    exact IpLayerNoHangs.unsent_burst_lt mem hrq hprep hunsent

end IpLayerTop

