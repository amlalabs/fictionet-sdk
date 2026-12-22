import IpLayer.Top.Rfc.PreparedRefusal
import IpLayer.Top.Rfc.IpProgressAux
import IpLayer.Top.Rfc.IpRelDeferred
import IpLayer.Effect.Ip.Deferred
import IpLayer.Effect.Ip.Unblocked
import LayerDeferred
import IpLayer.Lemmas.FitAfterAge
import IpLayer.Top.Rfc.Hosts

/-! # IP layer `prepare` obligation and owed-message helpers for `ip_meets_rfc_aux` -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerReassemble
open IpLayerSend IpLayerV4 IpLayerV6 IpLayerExpire
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
open scoped Classical

/-- An owed message that fits is held back at most by a deferral: once
`unblocked` clears it, `prepare` answers one. -/
theorem ip_held_of_fits
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (e4 : List Cidr4) (g4 : List U32) (g6 : List U128)
    {c e6 s q} (now : U64) (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (hinv6 : ReasmV6Inv (hostOf c e4 e6 g4 g6) q.reasm)
    (hunfq : ∀ e ∈ q.reasm, ¬ ∃ n z, Finished e.2 n z)
    (hfits : IpLayerFrontFitting.LeftOwed mem s.host (callNow now)) :
    ∃ s₁, (Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused mem).LayerInst.unblocked s = ok s₁ ∧
      Machines.Calls.OwesPrepare (Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused mem) s₁ now := by
  have hmax64 : core.num.U64.MAX.val = U64.max := by
    simp [core.num.U64.MAX, U64.max, U64.numBits]; rfl
  refine ⟨_, IpEffect.ip_unblocked_effect mem s, ?_⟩
  obtain ⟨P⟩ := ip_prepare_out mem c e4 e6 g4 g6 _ q now
    (ipInv_with_retry hinv core.num.U64.MAX none) hinv6 hunfq
  cases ho : P.o with
  | none =>
    have hnd : ¬ DeferredNow P.s' now := by
      intro hd
      unfold DeferredNow at hd
      rcases P.post.deferral with ⟨hdef, hret⟩ | ⟨_, _, hret, _⟩
      · rw [hdef, hret, callNow_val] at hd
        have hlt := P.post.inv.nowBelowMax
        simp only [hmax64, ne_eq, not_true_eq_false, false_or] at hd
        omega
      · exact hret rfl
    exact absurd hfits (P.post.none_left ho hnd)
  | some hd => exact ⟨hd, P.s', by rw [← ho]; exact P.post.prepare_eq⟩

theorem ip_owes_of_fits
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (e4 : List Cidr4) (g4 : List U32) (g6 : List U128)
    {c e6 s q} (now : U64) (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (hinv6 : ReasmV6Inv (hostOf c e4 e6 g4 g6) q.reasm)
    (hunfq : ∀ e ∈ q.reasm, ¬ ∃ n z, Finished e.2 n z)
    (hfits : IpLayerFrontFitting.LeftOwed mem s.host (callNow now)) :
    Machines.Calls.OwesPrepare (Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused mem) s now ∨
      Machines.Calls.HeldBack (Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused mem) s now := by
  obtain ⟨P⟩ := ip_prepare_out mem c e4 e6 g4 g6 s q now hinv hinv6 hunfq
  cases ho : P.o with
  | none =>
    by_cases hd : DeferredNow P.s' now
    · exact Or.inr (ip_held_of_fits mem e4 g4 g6 now hinv hinv6 hunfq hfits)
    · exact absurd hfits (P.post.none_left ho hd)
  | some hd => exact Or.inl ⟨hd, P.s', by rw [← ho]; exact P.post.prepare_eq⟩

theorem ip_meets_rfc_prepare
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (H : Whole.Hosts)
    (c₀ : Config) (e4 : List Cidr4) (g4 : List U32) (g6 : List U128)
    {ct : Whole.State → Prop}
    {s l h} (now : U64) (hrel : IpRelHosts mem H c₀ e4 g4 g6 ct s l h) :
    let m := Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused mem
    let r := Whole.whole H ipChoices
    let Rel := IpRelHosts mem H c₀ e4 g4 g6 ct
    ∃ o s' es, m.LayerInst.prepare s now = ok (o, s') ∧
      Rel s' (l ++ es) h ∧ r.At (r.clock l now) es ∧
      (∀ hd, o = some hd → hd.len.val ≤ RfcFormIpReading.ipMaxPacketLen ∧ hd.len.val = hd.requested.bytes.val ∧
        Machines.Calls.OnTime r l es (r.clock l now) (r.clock l now) ∧
        (∀ out : Slice U8, out.length = hd.len.val →
          ∃ s'' out' es', m.LayerInst.emit s' now out = ok (s'', out') ∧ out'.length = hd.len.val ∧
            Rel s'' (l ++ es ++ es') (h ++ [.down (.unit hd.requested out'.val)]) ∧
            r.At (r.clock (l ++ es) now) es' ∧
            Machines.Calls.OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) ∧
        (∀ f : fictionet_interface_datagrams.SendRefusal, ∃ s'' es', m.LayerInst.unsent s' now f = ok s'' ∧
          Rel s'' (l ++ es ++ es') (h ++ [.down (.request hd.requested), .unsent f]) ∧
          r.At (r.clock (l ++ es) now) es' ∧
          Machines.Calls.OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) ∧
        (∃ s'' es', m.LayerInst.deferred s' now = ok s'' ∧
          Machines.Calls.DeferredThen r RfcFormIpReading.ipReading Rel s'' (l ++ es) es' h hd.requested now ∧
          r.At (r.clock (l ++ es) now) es' ∧
          Machines.Calls.OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now))) ∧
      (o = none → Machines.Calls.OnTime r l es (r.clock l now + 1) (r.clock l now) ∧
        ((∃ s'', m.pull s' now = ok (.Nothing, s'')) →
          (∀ w : U64, m.LayerInst.wake s' = ok w → r.clock l now < w.val →
            ¬ r.Due (l ++ es) (r.clock l now)) ∧
          ∀ w : U64, m.LayerInst.wake s' = ok w → w.val = U64.max →
            r.Recoverable (l ++ es) (r.latest (l ++ es)) →
              Machines.Calls.QuietEnd true m s' (r.Finished (l ++ es)))) := by
  set r := Whole.whole H ipChoices
  set m := Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused mem
  have hmax64 : core.num.U64.MAX.val = U64.max := by
    simp [core.num.U64.MAX, U64.max, U64.numBits]; rfl
  refine Machines.Calls.prepare_of_plain (r := r)
    (sizedDown := fun (rd : fictionet_interface_packets.Frame U32) n => n = rd.bytes.val)
    (fun _ h => h) ?_ ?_
  · intro _ _ _ _ hrel'
    obtain ⟨c, e6, hc, q, hrq⟩ := hrel'
    have hHq := hrq.host
    exact ⟨c, e6, hc, q, { hrq with kept := hrq.kept.deferred (fun _ => rfl) }⟩
  obtain ⟨c, e6, hc, q, hrq⟩ := hrel
  have hHq := hrq.host
  have hrunC := hrq.runs
  have hrun := hrq.runsInit
  have hinv := hrq.inv
  have hinv6 := hrq.v6_entries
  have hkept := hrq.kept
  have hnow_eq := hrq.now_eq
  have hclk : r.clock l now = max (min now.val (U64.max - 1)) s.host.now.val := by
    simp only [Machines.Rfc.clock, Machines.callTime, r, hnow_eq]
  obtain ⟨P⟩ := ip_prepare_out mem c e4 e6 g4 g6 s q now hinv hinv6 (hinv.unfinished hrun)
  have hprep_ok := P.post.prepare_eq
  have hinv1 := P.post.inv
  have hinv6_1 := P.post.v6_inv
  have hnow_nil := P.post.now_idle
  have hnow_cons := P.post.now_moved
  have hruns1 := P.post.runs
  have hio1 := P.post.silent
  have hnil := P.post.owed_nil_none
  have honone := P.post.none_owed_nil
  have hcons := P.post.front
  have hndue1 := P.post.not_due
  set E := P.ag ++ P.ds.map (Whole.Ev.outTooBig (max (min now.val (U64.max - 1)) s.host.now.val)) ++ P.es with hE
  obtain ⟨hrun1C, hrun1CH⟩ := runs_append_steps hrunC hHq hruns1
    (fun e he => Whole.not_reconfig_of_below_nil (H := H) (ch := ipChoices) (hio1 e he).1 (hio1 e he).2.1)
    (fun e he => Whole.not_setsHost_of_above_nil (H := H) (ch := ipChoices) (hio1 e he).2.1)
  have hrun1 := runs_start_imp (fun _ h => h.1) hrun1C
  have hkept1 := kept_step (xs := []) hrun1 hkept
    (by simp [Whole.below_fixed H (hostOf c e4 e6 g4 g6), Machines.Calls.tookBelow, List.flatMap_eq_nil_iff.mpr (fun e he => (hio1 e he).1)])
    (by simp [Whole.above_fixed H (hostOf c e4 e6 g4 g6), Machines.Calls.tookAbove, List.flatMap_eq_nil_iff.mpr (fun e he => (hio1 e he).2.1)])
    (by simp [Whole.up_fixed H (hostOf c e4 e6 g4 g6), Machines.Calls.ups, List.flatMap_eq_nil_iff.mpr (fun e he => (hio1 e he).2.2.1)])
    (by simp [Whole.down_fixed H (hostOf c e4 e6 g4 g6), Machines.Calls.downs, List.flatMap_eq_nil_iff.mpr (fun e he => (hio1 e he).2.2.2.1)])
  have hnow1 : P.s'.host.now.val = r.latest (l ++ E) := by
    rw [latest_append, ← hnow_eq]
    cases hes : E with
    | nil =>
      have hde : P.ag = [] ∧ P.ds = [] ∧ P.es = [] := by simpa [E] using hes
      rw [hnow_nil hde.1 hde.2.1 hde.2.2]; simp [Machines.Rfc.latest]
    | cons e0 rest =>
      have hde : P.ag ≠ [] ∨ P.ds ≠ [] ∨ P.es ≠ [] := by
        by_cases h0 : P.ag = []
        · by_cases h1 : P.ds = []
          · right; right; intro h2; rw [hE, h0, h1, h2] at hes; simp at hes
          · exact Or.inr (Or.inl h1)
        · exact Or.inl h0
      rw [hnow_cons hde,
        latest_all_some r (e0 :: rest) (max (min now.val (U64.max - 1)) s.host.now.val)
          (fun e he => (hio1 e (by rw [hes]; exact he)).2.2.2.2) (List.cons_ne_nil _ _)]
      omega
  have hat1 : r.At (r.clock l now) E :=
    fun e he t' ht' => by erw [(hio1 e he).2.2.2.2, Option.some.injEq] at ht'; rw [← ht', hclk]
  have hmove : P.q'.aged = P.s'.host.now.val ∨ P.s'.host.now.val = r.clock l now := by
    by_cases hde : P.ag = [] ∧ P.ds = [] ∧ P.es = []
    · left
      have hr := hruns1
      rw [hE, hde.1, hde.2.1, hde.2.2] at hr
      simp only [List.map_nil, List.append_nil] at hr
      have hq' : P.q' = q := by
        have h0 := runs_nil_eq hr
        exact h0
      rw [hq', hnow_nil hde.1 hde.2.1 hde.2.2]
      exact hrq.aged
    · right
      have hde' : P.ag ≠ [] ∨ P.ds ≠ [] ∨ P.es ≠ [] := by
        by_cases h0 : P.ag = []
        · by_cases h1 : P.ds = []
          · exact Or.inr (Or.inr (fun h2 => hde ⟨h0, h1, h2⟩))
          · exact Or.inr (Or.inl h1)
        · exact Or.inl h0
      rw [hnow_cons hde', hclk]
  -- The call ends with the learned estimates aged to the clock (`IpRelPre.close`).
  obtain ⟨E1, q1, hrelA, hatA, honA, hq1eq⟩ := IpRelPre.close (s := P.s') hrun
    (fun k r hm _ => hinv.sound k r hm)
    { runs := hrun1C, host := hrun1CH, inv := hinv1, v6_entries := hinv6_1, kept := by simpa using hkept1, now_eq := hnow1 }
    hat1 hmove
  have hinvP := hinv1
  have hq1owed : q1.owed = P.q'.owed := (congrArg (fun x : Whole.State => x.owed) hq1eq).trans rfl
  have hq1reasm : q1.reasm = P.q'.reasm := (congrArg (fun x : Whole.State => x.reasm) hq1eq).trans rfl
  have hq1cfg : q1.cfg6 (hostOf c e4 e6 g4 g6) = P.q'.cfg6 (hostOf c e4 e6 g4 g6) :=
    (congrArg (fun x : Whole.State => x.cfg6 (hostOf c e4 e6 g4 g6)) hq1eq).trans rfl
  have hq1paths : q1.paths = { P.q'.paths with paths := q1.paths.paths } :=
    congrArg Whole.State.paths hq1eq
  have hq1slots : q1.pmtu6Slots = P.q'.pmtu6Slots := (congrArg (fun x : Whole.State => x.pmtu6Slots) hq1eq).trans rfl
  have haged1 : q1.aged = P.s'.host.now.val := hrelA.aged
  have hagedLe : P.q'.aged ≤ q1.aged := by rw [haged1]; exact hinvP.agedLe
  have hrun1C := hrelA.runs
  have hrun1 := hrelA.runsInit
  have hinv1 := hrelA.inv
  have hkept1 := hrelA.kept
  have hnow1 := hrelA.now_eq
  have hinv6_1 := hrelA.v6_entries
  have hHq1 := hrelA.host
  refine ⟨P.o, P.s', E1, hprep_ok, ⟨c, e6, hc, q1, hrelA⟩, hatA, ?_, ?_⟩
  · intro hd ho_eq
    cases hq1 : P.q'.owed with
    | nil =>
      have hnone := hnil hq1
      rw [ho_eq] at hnone; cases hnone
    | cons f rest =>
      obtain ⟨hd0, hsome, hlen_f, hlen_mtu, hnh_f, hby_f, htos_f, _, hfit_f⟩ :=
        hcons f rest hq1 (fun hdn => by have := P.post.deferred_none hdn; rw [ho_eq] at this; cases this)
      rw [ho_eq, Option.some.injEq] at hsome; subst hsome
      have hq1A : q1.owed = f :: rest := hq1owed.trans hq1
      have hfitA : decide (f.bytes.length ≥ 40 ∧ byteAt f.bytes 0 / 16 = 6) = true →
          f.bytes.length ≤ min (q1.cfg6 (hostOf c e4 e6 g4 g6)).mtu6
            (q1.paths.sendLimit (q1.cfg6 (hostOf c e4 e6 g4 g6)) (Whole.key6 f.bytes)) :=
        fun hv => IpLayerTop.fit_after_age hinvP hinv1 hagedLe hq1cfg hq1paths hq1slots rfl (hfit_f hv)
      have hmtu_le : c.mtu.val ≤ 65535 := hinv1.cfgOk.mtu_le
      refine ⟨by simp only [RfcFormIpReading.ipMaxPacketLen]; omega, by show hd.len.val = hd.requested.bytes.val; omega,
        honA,
        ?_, ?_, ?_⟩
      · -- `emit`
        intro out hout_len
        set t2 := r.clock (l ++ E1) now
        have ht2 : t2 = max (min now.val (U64.max - 1)) P.s'.host.now.val := by
          simp only [t2, Machines.Rfc.clock, Machines.callTime, r, ← hnow1]
        obtain ⟨s2, out', q2, hem⟩ :=
          emit_spec mem c e4 e6 g4 g6 P.s' q1 now t2 f rest out hinv1 hq1A (by omega) hfitA
        have hemit_ok := hem.emit_eq
        have hout'_len := hem.length_eq
        have hout'_w := hem.wire_eq
        have hnow2 := hem.now_val
        have hqr2 := hem.q_reasm_eq
        have hstep2 := hem.step
        have hinv2 := hem.inv
        obtain ⟨hrun2C, hrun2CH⟩ := runs_snoc_nr hrun1C hHq1 hstep2 (by not_reconfig) (by not_sets_host)
        have hrun2 := runs_start_imp (fun _ h => h.1) hrun2C
        have hkept2 := kept_step (xs := [.down (.unit hd.requested out'.val)]) hrun2 (by simpa using hkept1)
          (by simp [Machines.Calls.tookBelow, Whole.whole, Machines.Rfc.ofSteps])
          (by simp [Machines.Calls.tookAbove, Whole.whole, Machines.Rfc.ofSteps])
          (by simp [Machines.Calls.ups, Machines.Calls.Ev.asUp, List.filterMap_cons, List.filterMap_nil, Whole.whole, Machines.Rfc.ofSteps])
          (by
            simp only [Machines.Calls.downs, Machines.Calls.Ev.asDown, List.filterMap_cons, List.filterMap_nil,
              List.flatMap_singleton, Whole.whole, Machines.Rfc.ofSteps, List.forall₂_cons,
              RfcFormIpReading.ipReading, ipAddrOf_eq, ipWire_eq_wire, hnh_f, hout'_w, htos_f]
            exact ⟨by cases f; trivial, List.Forall₂.nil⟩)
        have hat_ev : r.At t2 [.out t2 f] := by
          intro x hx t' ht'
          simp only [List.mem_singleton] at hx; subst hx
          simp only [r, Whole.whole, Machines.Rfc.ofSteps, Option.some.injEq] at ht'; exact ht'.symm
        have hnow_c : s2.host.now.val = r.latest (l ++ E1 ++ [.out t2 f]) := by
          rw [latest_append, latest_singleton_some _ _ t2 rfl, ← hnow1, hnow2, ht2]; omega
        obtain ⟨es_c, q_c, hrel_c, hat_c, hon_c, -⟩ := IpRelPre.close (s := s2) hrun1
          (fun k r hm _ => hinv1.sound k r hm)
          { runs := hrun2C, host := hrun2CH, inv := hinv2, v6_entries := by rw [hqr2]; exact hinv6_1, kept := hkept2,
            now_eq := hnow_c } hat_ev
          (Or.inr (now_of_timed hnow_c hat_ev ⟨.out t2 f, List.mem_singleton_self _, rfl⟩
            (latest_le_clock r (l ++ E1) now)))
        exact ⟨s2, out', es_c, hemit_ok, by omega, ⟨c, e6, hc, q_c, hrel_c⟩, hat_c, hon_c⟩
      · -- `unsent`
        intro why
        obtain ⟨s2, q2, hun⟩ :=
          unsent_spec mem c e4 e6 g4 g6 P.s' q1 now why f rest hinv1 hq1A
        have hunsent_ok := hun.unsent_eq
        have hnow2 := hun.now_eq
        have hqr2 := hun.q_reasm_eq
        have hstep2 := hun.step
        have hinv2 := hun.inv
        obtain ⟨hrun2C, hrun2CH⟩ := runs_snoc_nr hrun1C hHq1 hstep2 (by not_reconfig) (by not_sets_host)
        have hrun2 := runs_start_imp (fun _ h => h.1) hrun2C
        have hkept2 := kept_step (xs := [.down (.request hd.requested), .unsent why]) hrun2 (by simpa using hkept1)
          (by simp [Machines.Calls.tookBelow, RfcFormIpReading.ipReading, Whole.whole, Machines.Rfc.ofSteps, ipSendRefusalOf_eq])
          (by simp [Machines.Calls.tookAbove, Whole.whole, Machines.Rfc.ofSteps])
          (by simp [Machines.Calls.ups, Machines.Calls.Ev.asUp, List.filterMap_cons, List.filterMap_nil, Whole.whole, Machines.Rfc.ofSteps])
          (by
            simp only [Machines.Calls.downs, Machines.Calls.Ev.asDown, List.filterMap_cons, List.filterMap_nil,
              List.flatMap_singleton, Whole.whole, Machines.Rfc.ofSteps, List.forall₂_cons,
              RfcFormIpReading.ipReading, ipAddrOf_eq, hnh_f, hby_f, htos_f]
            exact ⟨⟨trivial, trivial, trivial⟩, List.Forall₂.nil⟩)
        have hagedU : q2.aged = s2.host.now.val := by
          rcases IpLayerRuns.step_aged hstep2 with hq | hq
          · rw [hq, haged1, hnow2]
          · cases hq
        refine ⟨s2, [.outUnsent f (sendRefusalOf why)], hunsent_ok,
          ⟨c, e6, hc, q2, { aged := hagedU, runs := hrun2C, host := hrun2CH, inv := hinv2, v6_entries := by rw [hqr2]; exact hinv6_1, kept := hkept2, now_eq := ?_ }⟩,
          (fun x hx _ ht' => by simp only [List.mem_singleton] at hx; subst hx; cases ht'),
          onTime_of_runs mem H c e4 e6 g4 g6 P.s' s2 (l ++ E1) _ q1 q2 hrun1 hinv1 (HostIs.now (by assumption)) hrun2 hinv2 _
              (fun x hx _ ht' => by simp only [List.mem_singleton] at hx; subst hx; cases ht')⟩
        rw [latest_append, latest_singleton_none _ _ rfl, ← hnow1, hnow2]; omega
      · -- `deferred`
        obtain ⟨d, hd_ok, _⟩ := IpEffect.ip_deferred_effect mem P.s' now
        refine ⟨_, [], hd_ok,
          (by rw [List.append_nil]; exact ⟨c, e6, hc, IpRelCore.with_retry ⟨q1, hrelA⟩ d none⟩),
          (fun _ h => by cases h),
          fun hrec => by simpa using hrec⟩
  · -- `o = none`
    intro ho_none
    refine ⟨fun hrec => ?_,
      fun _ => ⟨fun _ _ _ hdue => hdue, fun w hw_ok hw_max hrec => ?_⟩⟩
    · have hrec1 := onTime_of_runs mem H c e4 e6 g4 g6 s P.s' l E1 q q1 hrun hinv (HostIs.now (by assumption)) hrun1 hinv1 (r.clock l now) hatA hrec
      obtain ⟨hlog1, _⟩ := not_overdue_of_recoverable mem H c e4 e6 g4 g6 P.s' (l ++ E1) q1 hrun1 hinv1 _ hrec1
      refine recoverable_of_not_overdue mem H c e4 e6 g4 g6 P.s' (l ++ E1) q1 (HostIs.now (by assumption)) hrun1 hinv1.toIpInv0 hlog1 _ ?_
      intro hov
      obtain ⟨k0, r0, hov⟩ := hov.fields
      have hm0 := hov.mem
      have hlt := hov.past_deadline
      have := hndue1 (k0, r0) (by rw [← hq1reasm]; exact hm0)
      rw [← hclk] at this
      dsimp only at this hlt
      omega
    dsimp only [m] at hw_ok
    obtain ⟨w0, hwk⟩ := wake_spec mem c e4 e6 g4 g6 P.s' q1 hinv1
    have hw0_ok := hwk.wake_eq
    have hw0_max := hwk.max_idle
    rw [hw_ok, Result.ok.injEq] at hw0_ok; subst hw0_ok
    show Machines.Calls.QuietEnd true m P.s' _
    by_cases hq1_nil : q1.owed = []
    · exact Or.inl (finished_of_nil (l ++ E1) q1 hrun1
        (not_overdue_of_recoverable mem H c e4 e6 g4 g6 P.s' (l ++ E1) q1 hrun1 hinv1 _ hrec).1 hq1_nil
        (hw0_max hq1_nil hw_max).1 hinv1.heldNone)
    · -- Owed after a `none`: the layer below deferred it. With no retry the wake
      -- is then not never; with a retry kept for the layer below, the release
      -- of the deferral (`unblocked`) leaves the message due at once.
      have hpos : 0 < U64.max := by simp [U64.max, U64.numBits]
      cases hretry : P.s'.retry with
      | none =>
        exfalso
        by_cases hl : IpEffect.DeferredLive P.s'
        · have := (hwk.owed_deferred hq1_nil hretry hl).2; omega
        · have := hwk.owed_zero hq1_nil hretry hl; omega
      | some _ =>
        obtain ⟨w1, hwk1⟩ := wake_spec mem c e4 e6 g4 g6 _ q1
          (ipInv_with_retry hinv1 core.num.U64.MAX none)
        have hz := hwk1.owed_zero hq1_nil rfl (fun hl => hl.1 hmax64)
        exact Or.inr ⟨_, w1, IpEffect.ip_unblocked_effect mem P.s', hwk1.wake_eq, by omega⟩

end IpLayerTop
