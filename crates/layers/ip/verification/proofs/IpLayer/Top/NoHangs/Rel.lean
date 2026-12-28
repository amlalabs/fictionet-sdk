import IpLayer.Top.Rfc.IpMeetsRfcAux
import IpLayer.Step.NoHangs.Burst
import IpLayer.Step.NoHangs.Prepare
import IpLayer.Step.NoHangs.Silent
import IpLayer.Lemmas.StepCounts
import IpLayer.Effect.Ip.Deferred
import CoreProofs.Lemmas.NoHangs

/-! # IP does not hang, on the relation with its arena counts fixed

`ip_rel_no_hangs`: on the states `IpRelCore` relates with runs from a start
whose reassembly slots are `K` and whose ICMP places are `N`
(`Whole.Step` keeps both, `IpInv` ties them to the native counts), IP
meets `Machines.Calls.NoHangs` with `K + 8192 * N + 1` silent moves: a
message leaves in at most 8192 frames, and each is refused by itself.

* silent moves: `silentMeasure now s`, the reassemblies in use, the
  frames owed and `[not deferred at the call's clock]`, is at most
  `K + 8192 * N + 1`, and `unsent` and `deferred` lower it
  (`Step/NoHangs/Silent.lean`);
* `work now s = 2 * ipBurst s + [not deferred at the call's clock]`: `emit`
  and `unsent` lower `ipBurst` (`Step/NoHangs/Burst.lean`); a deferral
  keeps it and sets the deferral at the call's clock, which `prepare`
  answering a message shows was not set (`Step/NoHangs/Prepare.lean`);
  `pull` answers `Nothing`, and a poll that finds nothing leaves a wake
  after the call (`wake_gt`).
* the rank is `ipRank`: `prepare` and the moves do not raise it, and a due
  IP that rests lowers it (`rank_lt_of_due`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerReassemble
open IpLayerSend IpLayerV4 IpLayerV6 IpLayerExpire IpLayerTop IpEffect
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
set_option autoImplicit false

namespace IpLayerNoHangs

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- The reassemblies in use are at most the slots. -/
theorem activeSlots_le (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : activeSlots mem s ≤ s.reasm.count.val := by
  unfold activeSlots
  split
  · exact (List.countP_le_length).trans (List.length_take_le _ _)
  · exact Nat.zero_le _

theorem ipRank_eq (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) :
    ipRank mem s = ipBurst mem s + wantWeight s.host.want_wake := by
  unfold ipRank ipBurst; omega

/-- **IP does not hang** on the states related with runs from arena counts
`K` and `N`. -/
theorem ip_rel_no_hangs (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (H : Whole.Hosts)
    (c₀ : Config) (e4 : List Cidr4) (g4 : List U32) (g6 : List U128) (K N : Nat)
    (hH : HostsOf H c₀ e4 g4 g6) :
    NoHangs
      (Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused
        mem)
      (fun s => ∃ l h, IpRelHosts mem H c₀ e4 g4 g6 (fun q => q.slots = K ∧ q.ring = N) s l h)
      (K + 8192 * N + 1) := by
  classical
  have hm := ip_meets_rfc_aux mem H c₀ e4 g4 g6 (ct := fun q => q.slots = K ∧ q.ring = N) hH
  -- The prepare post of a related state.
  have post : ∀ {s l h} {now : U64} {o s'},
      IpRelHosts mem H c₀ e4 g4 g6 (fun q => q.slots = K ∧ q.ring = N) s l h →
      Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare mem s now = ok (o, s') →
      ∃ (c : Config) (e6 : Addresses6), ∃ q q1 ag ds es, PreparePost mem c e4 e6 g4 g6 s q now o s' q1 ag ds es := by
    intro s l h now o s' ⟨c, e6, _, q, hrq⟩ e
    obtain ⟨q1, ag, ds, es, P⟩ :=
      ip_prepare_spec_at mem c e4 e6 g4 g6 s q now hrq.inv hrq.v6_entries
        (hrq.inv.unfinished hrq.runsInit) e
    exact ⟨c, e6, q, q1, ag, ds, es, P⟩
  have pullNothing : ∀ {s s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (now : U64) {p},
      Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.pull
        mem s now = ok (p, s') → p = .Nothing ∧ s' = s := by
    intro s s' now p e
    rw [pull_spec, ok.injEq, Prod.mk.injEq] at e
    exact ⟨e.1.symm, e.2.symm⟩
  -- A poll that finds nothing leaves a wake after the call.
  have noRest : ∀ {now : U64} {s s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {w : U64}, now.val < U64.max / 2 →
      (∃ l h, IpRelHosts mem H c₀ e4 g4 g6 (fun q => q.slots = K ∧ q.ring = N) s l h) →
      Rest (Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused
        mem) now s s' →
      Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wake mem s' = ok w →
      w.val ≤ now.val → False := by
    intro now s s' w early ⟨l, h, rel⟩ ⟨s₁, e, pl⟩ hw hle
    obtain ⟨-, rfl⟩ := pullNothing now pl
    obtain ⟨_, _, q, q1, ag, ds, es, P⟩ := post rel e
    have := P.wake_gt rfl hw early
    omega
  have base : NoHangs
      (Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused
          mem)
      (fun s => ∃ l h, IpRelHosts mem H c₀ e4 g4 g6 (fun q => q.slots = K ∧ q.ring = N) s l h)
      (2 * (2 * K + 8192 * N) + 1) := by
    refine NoHangs.of_meetsRfc hm
      (fun now s => 2 * ipBurst mem s + (if DeferralUsed s now then 0 else 1)) ?_ ?_ ?_ (ipRank mem) ?_ ?_ ?_
    · -- bounded
      intro now s _ ⟨l, h, _, _, _, q, hrq⟩
      obtain ⟨q₀, ⟨-, hK, hN⟩, hs, hr⟩ := IpLayerRuns.runs_counts_host hrq.runs.any
      have h1 := hrq.inv.slotsFrozen
      have h2 := hrq.inv.ringFrozen
      have h3 := activeSlots_le mem s
      have h4 := hrq.inv.owed.len_le
      have h5 := hrq.inv.owed.frames_le
      unfold ipBurst
      rw [hrq.inv.owed.framesOwed]
      split_ifs <;> omega
    · -- every step lowers `work`
      intro now s s' sent early ⟨l, h, rel⟩ st
      obtain ⟨_, _, _, q, hrq⟩ := id rel
      cases st with
      | taken e => cases (pullNothing now e).1
      | up e => cases (pullNothing now e).1
      | emit e len w =>
        have := emit_burst_lt mem hrq e len w
        split_ifs <;> omega
      | @unsent s₁ _ hd f e u =>
        have := unsent_burst_lt mem (why := f) hrq e u
        split_ifs <;> omega
      | @deferred s₁ _ hd e d =>
        obtain ⟨_, _, q', q1, ag, ds, es, P⟩ := post rel e
        have hb := P.burst_le
        have hnd : ¬ DeferralUsed s now := P.deferral_unused_of_offer
        obtain ⟨dd, hdd, hddv⟩ := ip_deferred_effect mem s₁ now
        obtain rfl : s' = { s₁ with deferred_at := dd, retry := none } := by
          have e2 := d.symm.trans hdd
          rwa [ok.injEq] at e2
        have hdn' : DeferralUsed { s₁ with deferred_at := dd, retry := none } now :=
          ⟨rfl, by simpa only [Machines.callNow_val] using hddv⟩
        have hbe : ipBurst mem { s₁ with deferred_at := dd, retry := none } = ipBurst mem s₁ := rfl
        simp only [hdn', hnd, ↓reduceIte]
        omega
    · -- no poll that finds nothing leaves a wake that has come
      intro now s s' w early p re hw hle _
      exact (noRest early p re hw hle).elim
    · -- a due IP's silent moves do not raise the rank
      intro now s s' w early ⟨l, h, rel⟩ hw hle st
      obtain ⟨_, _, _, q, hrq⟩ := id rel
      cases st with
      | taken e => cases (pullNothing now e).1
      | @unsent s₁ _ hd f e u =>
        obtain ⟨_, _, q', q1, ag, ds, es, P⟩ := post rel e
        have hlt := unsent_burst_lt mem (why := f) hrq e u
        have hwe := unsent_want_eq mem (now := now) (why := f) u
        have hwt := P.want_weight
        rw [ipRank_eq, ipRank_eq, hwe]
        omega
      | @deferred s₁ _ hd e d =>
        obtain ⟨_, _, q', q1, ag, ds, es, P⟩ := post rel e
        obtain ⟨dd, hdd, -⟩ := ip_deferred_effect mem s₁ now
        obtain rfl : s' = { s₁ with deferred_at := dd, retry := none } := by
          have e2 := d.symm.trans hdd
          rwa [ok.injEq] at e2
        exact P.rank_le
    · -- a due IP's rest does not raise the rank
      intro now s s' w early ⟨l, h, rel⟩ hw hle ⟨s₁, e, pl⟩
      obtain ⟨-, rfl⟩ := pullNothing now pl
      obtain ⟨_, _, q, q1, ag, ds, es, P⟩ := post rel e
      exact P.rank_le
    · -- a due IP that sends nothing while the layer below decides nothing rests with a lower rank
      intro now s s₁ s' n w w' early p hw hle run re hw' hlt
      cases run with
      | nil =>
        obtain ⟨l, h, rel⟩ := p
        obtain ⟨_, _, _, q₀, before⟩ := id rel
        obtain ⟨s₂, e, pl⟩ := re
        obtain ⟨-, rfl⟩ := pullNothing now pl
        obtain ⟨_, _, q, q1, ag, ds, es, P⟩ := post rel e
        exact Or.inr (P.rank_lt_of_due ⟨before.inv.routes4Empty, before.inv.routes6Empty⟩ rfl hw hle early)
      | taken e _ => cases (pullNothing now e).1
      | rest re2 hw2 hle2 _ _ => exact (noRest early p re2 hw2 hle2).elim
  -- The silent moves lower `silentMeasure`, which is at most `K + N + 1`.
  have silentLe : ∀ {now : U64} {s s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {k : Nat},
      now.val < U64.max / 2 →
      Silent (Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused
        mem) now s k s' →
      (∃ l h, IpRelHosts mem H c₀ e4 g4 g6 (fun q => q.slots = K ∧ q.ring = N) s l h) →
      k ≤ silentMeasure mem now s := by
    intro now s s' k early run
    induction run with
    | nil => intro _; omega
    | @step s s₁ s' k st rest ih =>
      intro p
      have := ih (base.keepsStep p st)
      obtain ⟨l, h, _, _, _, q, hrq⟩ := p
      cases st with
      | taken e => cases (pullNothing now e).1
      | @unsent _ _ _ f e u => have := unsent_silentMeasure_lt mem (why := f) hrq e u; omega
      | deferred e d => have := deferred_silentMeasure_lt mem hrq e d; omega
    | rest re ew le _ _ _ => intro p; exact (noRest early p re ew le).elim
  refine { base with silent := ?_ }
  intro now s s' early p run
  have hk := silentLe early run p
  obtain ⟨l, h, _, _, _, q, hrq⟩ := p
  obtain ⟨q₀, ⟨-, hK, hN⟩, hs, hr⟩ := IpLayerRuns.runs_counts_host hrq.runs.any
  have h1 := hrq.inv.slotsFrozen
  have h2 := hrq.inv.ringFrozen
  have h3 := activeSlots_le mem s
  have h4 := hrq.inv.owed.len_le
  have h5 := hrq.inv.owed.frames_le
  rw [← hrq.inv.owed.framesOwed] at h5
  unfold silentMeasure at hk
  split_ifs at hk <;> omega

end IpLayerNoHangs
