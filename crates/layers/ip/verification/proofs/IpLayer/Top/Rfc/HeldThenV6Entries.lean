import IpLayer.Lemmas.SpecFields.WholeAnyIds4
import IpLayer.Lemmas.V6.Reasm.V6HeldData
import IpLayer.Step.V4.Reasm
import IpLayer.Step.V4.Refused
import IpLayer.Step.V6.Icmp
import IpLayer.Top.Rfc.HandedBack
import IpLayer.Top.Rfc.IpReadingBridge
import IpLayer.Top.Rfc.IpRelClose
import IpLayer.Top.Rfc.HeldRests
import IpLayer.Inv.IpInv.FrameTactic
import IpLayer.Lemmas.SpecFields.HostStep

/-! # IP layer top theorem against `rfc/ip` (`Whole.wholeAnyIds4`)

This file: `heldThen_v4`, `held_v4_onTime`, `walkFrom_cfg6`, `accepted6_cfg6`, `heldThen_v6_entries`, `heldThen_v6_stored`, and more. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerReassemble
open IpLayerSend IpLayerV4 IpLayerV6 IpLayerId4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
open scoped Classical

/-! ## `HeldThen` helpers for `V4HeldData` and `V6HeldData` -/

/-- What IP keeps of a refusal while it holds the packet. -/
private theorem held_refused_is {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) {why}
    {refusal : Option (fictionet_interface_datagrams.Datagram (Slice U8) × Refused)} (names : refusal_of why = ok refusal) :
    (Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32LeadingFrameU32SendRefusalOptionRefused mem).held_refused
      s why = ok (refusal.map Prod.snd) := by
  change Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32LeadingFrameU32SendRefusalOptionRefused.held_refused mem s why = _
  unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32LeadingFrameU32SendRefusalOptionRefused.held_refused
  rw [names, bind_ok]
  cases refusal <;> rfl

/-- The clock stays when the call comes no later. -/
private theorem tick_still {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {now : U64} (early : min now.val (U64.max - 1) ≤ host.now.val) : Host.tick mem host now = ok (host.now, host) := by
  have : ¬ callNow now > host.now := fun past => by
    have : host.now.val < (callNow now).val := past
    rw [callNow_val] at this; omega
  rw [host_tick_spec]
  simp [this]

theorem heldThen_v4
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128) {ct : Whole.State → Prop}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State} {l : List Whole.Ev} {h : List IpEv}
    (now : U64)
    {H : Whole.Hosts}
    (hrunC : DrawsRun H ct (counterOf c) (hostIds s.host) l q)
    (hH : HostIs mem H q (hostOf c e4 e6 g4 g6))
    (hinv6 : ReasmV6Inv (hostOf c e4 e6 g4 g6) q.reasm)
    (hkept : Machines.Calls.Kept (Whole.wholeAnyIds4 H ipChoices) RfcFormIpReading.ipReading l h)
    (hnow_eq : s.host.now.val = (Whole.wholeAnyIds4 H ipChoices).latest l)
    (hnow_ge : min now.val (U64.max - 1) ≤ s.host.now.val)
    (hd : V4HeldData mem c e4 e6 g4 g6 s q) :
    Machines.Calls.HeldThen
      (Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32LeadingFrameU32SendRefusalOptionRefused mem)
      (Whole.wholeAnyIds4 H ipChoices) RfcFormIpReading.ipBackUp
      (IpRelCore mem H c e4 e6 g4 g6 ct) s l h now := by
  have hrun := hrunC.runs
  set r := Whole.wholeAnyIds4 H ipChoices
  have hclk_eq : r.clock l now = s.host.now.val := by
    simp only [Machines.Rfc.clock, Machines.callTime, r, ← hnow_eq]; omega
  obtain ⟨r', hrel_post⟩ :=
    reasm_release_spec mem (hostOf c e4 e6 g4 g6) s.reasm
      (q.reasm.filter (fun e => decide (e.1 ≠ hd.k))) hd.idx hd.k hd.heldInv
  have hrel_ok := hrel_post.ok_eq
  have hrinv' := hrel_post.inv
  have hcnt_r' := hrel_post.count_eq
  have hdm_r' := hrel_post.data_max_eq
  have hhold_r' := hrel_post.holding_count
  let q_filt := hd.releasedState
  have hinv_r' : IpInv mem c e4 e6 g4 g6 { s with host := s.host, reasm := r' } q_filt :=
    { toIpInv0 := IpInvFrame.inv0_frame hd.hostInv [.reasmMemory, .reasmSlots, .reasmHolding, .reasmEarliest] []
        (by ip_frame_same [hrel_post.count_eq, hrel_post.data_max_eq])
        (by ip_frame_same)
        (by
          ip_frame_rest
          case reasm => exact hrinv'),
      holdNone := hhold_r' }
  have hinv6_filt : ReasmV6Inv (hostOf c e4 e6 g4 g6) q_filt.reasm := reasmV6Inv_filter hinv6 _
  have hlt_hold : s.reasm.holding < s.reasm.count := by rw [hd.holdingEq]; exact hd.idxLt
  obtain ⟨ss, bs, hsl⟩ := hd.heldInv.wf.memSlices
  have hss := hsl.slots_ref
  obtain ⟨hvl, hv4_sl, hcast_sl⟩ := hd.slotV4 ss hss
  have hidx_ok : Slice.index_usize ss hd.idx = ok (ss.val[hd.idx.val]'hvl) := by
    obtain ⟨x, hx, hxv⟩ := ok_of_spec (Slice.index_usize_spec ss hd.idx (by simpa [Slice.length] using hvl))
    rw [hx, hxv]
  have hslot_ok : reasm.Reassembly.slot mem s.reasm hd.idx = ok (ss.val[hd.idx.val]'hvl) := by
    unfold reasm.Reassembly.slot; rw [hss, bind_ok, hidx_ok]
  have hrel_none : Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release mem s now none =
      ok { s with host := s.host, reasm := r' } := by
    unfold Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release
    have hlt_idx : hd.idx < s.reasm.count := hd.idxLt
    simp only [hd.holdingEq, hlt_idx, ↓reduceIte, bind_ok, hslot_ok, hd.unitOk, hrel_ok]
  have hrel_some_none : Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release mem s now (some none) =
      ok { s with host := s.host, reasm := r' } := by
    unfold Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release
    have hlt_idx : hd.idx < s.reasm.count := hd.idxLt
    simp only [hd.holdingEq, hlt_idx, ↓reduceIte, bind_ok, hslot_ok, hd.unitOk, hrel_ok]
  have hheld_ok :
      Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32LeadingFrameU32SendRefusalOptionRefused.held
        mem s = ok (some hd.u) := by
    unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32LeadingFrameU32SendRefusalOptionRefused.held
    have hnge_idx : ¬ (hd.idx >= s.reasm.count) := by have := hd.idxLt; scalar_tac
    simp only [hd.holdingEq, hnge_idx, ↓reduceIte, hss, bind_ok, hidx_ok, hd.unitOk, hv4_sl, hcast_sl, hd.heldOk]
  obtain ⟨ev_comp, u', hcomp⟩ :=
    hd.completed_step s.host.now.val
  have hstep_comp := hcomp.step
  have hcomp_bel := Whole.io_below (H' := H) hcomp.below
  have hcomp_abv := Whole.io_above (H' := H) hcomp.above
  have hcomp_up := Whole.io_up (H' := H) hcomp.up
  have hcomp_dwn := Whole.io_down (H' := H) hcomp.down
  have hcomp_tm := hcomp.time.imp (Whole.io_time (H' := H)) (Whole.io_time (H' := H))
  have hru_comp := hcomp.read
  obtain ⟨hrun_compC, hH_comp⟩ := runs_snoc_nr hrunC hH hstep_comp
    (Whole.not_reconfig_of_below_nil (H := H) (ch := ipChoices) hcomp_bel hcomp_abv)
    (Whole.not_setsHost_of_above_nil (H := H) (ch := ipChoices) hcomp_abv) (.still hcomp.silent4)
  have hrun_comp := hrun_compC.runs
  have hnow_comp : s.host.now.val = r.latest (l ++ [ev_comp]) := by
    rw [latest_append, ← hnow_eq]
    rcases hcomp_tm with htn | hts
    · rw [latest_singleton_none _ _ htn]; simp
    · rw [latest_singleton_some _ _ _ hts, Nat.max_self]
  constructor
  · let ev_drop : Whole.Ev := .releaseHeld s.host.now.val hd.k (some (wire hd.unit.val, castOf hd.cast))
    have hstep_drop := hd.released_step s.host.now.val
    obtain ⟨hrun_dropC, hH_drop⟩ := runs_snoc_nr hrunC hH hstep_drop id id (.still rfl)
    have hrun_drop := hrun_dropC.runs
    have hkept_drop := kept_step (xs := [.released]) hrun_drop hkept
      (by simp [Machines.Calls.tookBelow, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
      (by simp [Machines.Calls.tookAbove, RfcFormIpReading.ipReading, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
      (by simp [Machines.Calls.ups, Machines.Calls.Ev.asUp, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
      (by simp [Machines.Calls.downs, Machines.Calls.Ev.asDown, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
    have hat_ev : r.At (r.clock l now) [ev_drop] := by
      intro x hx t' ht'; simp only [List.mem_singleton] at hx; subst hx
      simp only [r, ev_drop, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps, Option.some.injEq] at ht'
      rw [← ht', hclk_eq]
    have hnow_drop : s.host.now.val = r.latest (l ++ [ev_drop]) := by
      rw [latest_append, latest_singleton_some _ _ s.host.now.val rfl, ← hnow_eq, Nat.max_self]
    obtain ⟨es_c, q_c, hrel_c, hat_c, hon_c, -⟩ := IpRelPre.close (s := { s with host := s.host, reasm := r' }) hrun
      (held_sound hrun hd.memQ hd.finished hd.hostInv.sound)
      { runs := hrun_dropC, host := hH_drop, inv := hinv_r', v6_entries := hinv6_filt, kept := hkept_drop, now_eq := hnow_drop }
      hat_ev (Or.inr hclk_eq.symm)
    exact ⟨{ s with host := s.host, reasm := r' }, es_c, hrel_none, ⟨q_c, hrel_c⟩, hat_c, hon_c⟩
  · refine ⟨some hd.u, hheld_ok, fun x hx => ?_⟩
    injection hx with hx; subst hx
    have hkept_up := kept_step (xs := [.up (.record hd.u)]) hrun_comp hkept
      (by simp [Machines.Calls.tookBelow, hcomp_bel])
      (by simp [Machines.Calls.tookAbove, hcomp_abv])
      (by simp [Machines.Calls.ups, Machines.Calls.Ev.asUp, hcomp_up, readUp4_to_reading hd.u u' hru_comp])
      (by simp [Machines.Calls.downs, Machines.Calls.Ev.asDown, hcomp_dwn])
    have hat_ev : r.At (r.clock l now) [ev_comp] := by
      intro y hy t' ht'
      simp only [List.mem_singleton] at hy; subst hy
      rcases hcomp_tm with htn | hts
      · rw [htn] at ht'; cases ht'
      · rw [hts, Option.some.injEq] at ht'; rw [← ht', hclk_eq]
    have done : IpRelPre mem H c e4 e6 g4 g6 ct (V6ZeroStored (protocolConfig6 (hostOf c e4 e6 g4 g6))) { s with host := s.host, reasm := r' } (l ++ [ev_comp])
        (h ++ [.up (.record hd.u)]) q_filt :=
      { runs := hrun_compC, host := hH_comp, inv := hinv_r', v6_entries := hinv6_filt, kept := hkept_up, now_eq := hnow_comp }
    have start := held_sound hrun hd.memQ hd.finished hd.hostInv.sound
    constructor
    · obtain ⟨es_c, q_c, hrel_c, hat_c, hon_c, -⟩ := done.close hrun start hat_ev (Or.inr hclk_eq.symm)
      exact ⟨{ s with host := s.host, reasm := r' }, es_c, hrel_none, ⟨q_c, hrel_c⟩, hat_c, hon_c⟩
    · intro why hbu
      have upward : ∃ up, hd.u = .Upward up := by
        cases is : hd.u with
        | Upward up => exact ⟨up, rfl⟩
        | ProbeDue => rw [is] at hru_comp; cases hru_comp
      obtain ⟨s', es, ends, rel, at_, onTime⟩ := done.handed_back (now := s.host.now) hrun start (hclk_eq ▸ hat_ev) hbu upward
        le_rfl (fun _ _ _ => rfl) (call := fun _ which => v4.refused mem s.host s.host.now hd.cast false hd.unit which) (fun pr d which is => by
          obtain ⟨hdg_w, hdg_cast⟩ := hd.transportEq pr d is
          rw [hdg_w, hdg_cast]
          exact v4_given_back hinv_r' _ hd.cast hd.unit which)
      rw [List.append_assoc] at rel
      rw [hclk_eq]
      rcases ends with ⟨pr, er, rfl, rfl⟩ | ⟨pr, d, which, h', is, names, called, rfl⟩
      · exact ⟨none, held_refused_is s (refusal := none) rfl, _, es, hrel_some_none, rel, at_, onTime⟩
      · refine ⟨some which, held_refused_is s names, _, es, ?_, rel, at_, onTime⟩
        have still := tick_still (mem := mem) hnow_ge
        show Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release mem s now (some (some which)) = _
        unfold Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release
        have hlt_idx : hd.idx < s.reasm.count := hd.idxLt
        simp only [hd.holdingEq, hlt_idx, ↓reduceIte, still, bind_ok, hslot_ok, hd.unitOk, hv4_sl, hcast_sl, hrel_ok]
        rw [Std.uncurry_apply_pair, called, bind_ok]

theorem held_v4_onTime
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q q0 : Whole.State} {l0 es : List Whole.Ev}
    {H : Whole.Hosts}
    (hrun0 : IpLayerRuns.Runs H ipChoices l0 q0)
    (hsound0 : ∀ k r, (k, r) ∈ q0.reasm → (¬ ∃ n z, Finished r n z) → IpLayerRuns.Sound r)
    (hrun : IpLayerRuns.Runs H ipChoices (l0 ++ es) q) (hH : HostIs mem H q (hostOf c e4 e6 g4 g6))
    (hd : V4HeldData mem c e4 e6 g4 g6 s q) (t : Nat)
    (hat : (Whole.wholeAnyIds4 H ipChoices).At t es) :
    Machines.Calls.OnTime (Whole.wholeAnyIds4 H ipChoices) l0 es t t := by
  intro hrec
  obtain ⟨hlog, hno⟩ := not_overdue_of_recoverable_sound H l0 q0 hrun0 hsound0 t hrec
  obtain ⟨hlog', hno'⟩ := IpLayerRuns.onTime_extend hrun0 hrun hlog hno
    (fun e he => by
      cases hte : (Whole.wholeAnyIds4 H ipChoices).time e with
      | none => exact Or.inl rfl
      | some te => exact Or.inr (by rw [hat e he te hte]))
  let q_filt := hd.releasedState
  obtain ⟨ev_comp, _, hcomp⟩ := hd.completed_step t
  have hstep_comp := hcomp.step
  have below := Whole.io_below (H' := H) hcomp.below
  have above := Whole.io_above (H' := H) hcomp.above
  have htm_c := hcomp.time.imp (Whole.io_time (H' := H)) (Whole.io_time (H' := H))
  have hown_c : (Whole.wholeAnyIds4 H ipChoices).Own ev_comp := ⟨below, above⟩
  obtain ⟨hrun_comp, hH_comp⟩ := runsInit_snoc_nr hrun hH hstep_comp
    (Whole.not_reconfig_of_below_nil (H := H) (ch := ipChoices) hown_c.1 hown_c.2)
    (Whole.not_setsHost_of_above_nil (H := H) (ch := ipChoices) hown_c.2)
  obtain ⟨hlog2, hno2⟩ := IpLayerRuns.onTime_extend hrun hrun_comp hlog' hno'
    (es := [ev_comp]) (fun e he => by simp only [List.mem_singleton] at he; subst he; exact htm_c)
  obtain ⟨ext, hown, hfrom, hfin⟩ :=
    recoverable_of_not_overdue mem H c e4 e6 g4 g6 s _ q_filt hH_comp.now hrun_comp hd.hostInv hlog2 t
      hno2
  refine ⟨ev_comp :: ext, ?_, ?_, by simpa [List.append_assoc] using hfin⟩
  · intro e he
    rcases List.mem_cons.mp he with rfl | h2
    · exact hown_c
    · exact hown e h2
  · intro e he t' ht'
    rcases List.mem_cons.mp he with rfl | h2
    · rcases htm_c with htn | hts
      · rw [htn] at ht'; cases ht'
      · rw [hts, Option.some.injEq] at ht'; omega
    · exact hfrom e h2 t' ht'

private theorem walkFrom_cfg6 (cfg : HostConfig) (q : Whole.State) (p : Bytes)
    (limit nh position field : Nat) (first : Bool) :
    walkFrom (q.cfg6 cfg) p limit nh position field first =
      walkFrom cfg p limit nh position field first := by
  have optionsRaw_eq : ∀ group hop fuel position finish,
      optionsRaw (q.cfg6 cfg) p group hop fuel position finish =
        optionsRaw cfg p group hop fuel position finish := by
    intro group hop fuel
    induction fuel with
    | zero => intros; rfl
    | succ fuel ih =>
      intro position finish
      simp only [optionsRaw, ih]
      rfl
  have options_eq : ∀ group hop fuel position finish,
      options (q.cfg6 cfg) p group hop fuel position finish =
        options cfg p group hop fuel position finish := by
    intro group hop fuel position finish
    simp only [options, optionsRaw_eq]
  have walk_eq : ∀ group fuel nh position field first,
      walk (q.cfg6 cfg) p limit group fuel nh position field first =
        walk cfg p limit group fuel nh position field first := by
    intro group fuel
    induction fuel with
    | zero => intros; rfl
    | succ fuel ih =>
      intro nh position field first
      simp only [walk, options_eq, ih]
      rfl
  exact walk_eq _ _ _ _ _ _

private theorem accepted6_cfg6 (cfg : HostConfig) (q : Whole.State) (p : Bytes)
    (protocol position : Nat) : Accepted6 (q.cfg6 cfg) p protocol position ↔
      Accepted6 cfg p protocol position := by
  unfold Accepted6
  rw [walkFrom_cfg6]
  rfl

theorem heldThen_v6_entries
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128) {ct : Whole.State → Prop}
    (zeroOk : FictionetSpec.Ip.Host.Zero → Prop)
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State} {l : List Whole.Ev} {h : List IpEv}
    (now : U64)
    {H : Whole.Hosts}
    (hrunC : DrawsRun H ct (counterOf c) (hostIds s.host) l q)
    (hH : HostIs mem H q (hostOf c e4 e6 g4 g6))
    (hkept : Machines.Calls.Kept (Whole.wholeAnyIds4 H ipChoices) RfcFormIpReading.ipReading l h)
    (hnow_eq : s.host.now.val = (Whole.wholeAnyIds4 H ipChoices).latest l)
    (hnow_ge : min now.val (U64.max - 1) ≤ s.host.now.val)
    (hd : V6HeldStoredData mem c e4 e6 g4 g6 s q)
    (remainder : ReasmV6Entries zeroOk (q.reasm.filter (fun e => decide (e.1 ≠ hd.k)))) :
    Machines.Calls.HeldThen
      (Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32LeadingFrameU32SendRefusalOptionRefused mem)
      (Whole.wholeAnyIds4 H ipChoices) RfcFormIpReading.ipBackUp
      (IpRelEntries mem H c e4 e6 g4 g6 ct zeroOk) s l h now := by
  have hrun := hrunC.runs
  set r := Whole.wholeAnyIds4 H ipChoices
  have hclk_eq : r.clock l now = s.host.now.val := by
    simp only [Machines.Rfc.clock, Machines.callTime, r, ← hnow_eq]; omega
  obtain ⟨r', hrel_post⟩ :=
    reasm_release_spec mem (hostOf c e4 e6 g4 g6) s.reasm
      (q.reasm.filter (fun e => decide (e.1 ≠ hd.k))) hd.idx hd.k hd.heldInv
  have hrel_ok := hrel_post.ok_eq
  have hrinv' := hrel_post.inv
  have hcnt_r' := hrel_post.count_eq
  have hdm_r' := hrel_post.data_max_eq
  have hhold_r' := hrel_post.holding_count
  let q_filt : Whole.State := { q with reasm := q.reasm.filter (fun e => decide (e.1 ≠ hd.k)), held := none }
  have hinv_r' : IpInv mem c e4 e6 g4 g6 { s with host := s.host, reasm := r' } q_filt :=
    { toIpInv0 := IpInvFrame.inv0_frame hd.hostInv [.reasmMemory, .reasmSlots, .reasmHolding, .reasmEarliest] []
        (by ip_frame_same [hrel_post.count_eq, hrel_post.data_max_eq])
        (by ip_frame_same)
        (by
          ip_frame_rest
          case reasm => exact hrinv'),
      holdNone := hhold_r' }
  have hinv6_filt : ReasmV6Entries zeroOk q_filt.reasm := remainder
  have hlt_hold : s.reasm.holding < s.reasm.count := by rw [hd.holdingEq]; exact hd.idxLt
  obtain ⟨ss, bs, hsl⟩ := hd.heldInv.wf.memSlices
  have hss := hsl.slots_ref
  obtain ⟨hvl, hv6_sl, hcast_sl⟩ := hd.slotV6 ss hss
  have hidx_ok : Slice.index_usize ss hd.idx = ok (ss.val[hd.idx.val]'hvl) := by
    obtain ⟨x, hx, hxv⟩ := ok_of_spec (Slice.index_usize_spec ss hd.idx (by simpa [Slice.length] using hvl))
    rw [hx, hxv]
  have hslot_ok : reasm.Reassembly.slot mem s.reasm hd.idx = ok (ss.val[hd.idx.val]'hvl) := by
    unfold reasm.Reassembly.slot; rw [hss, bind_ok, hidx_ok]
  have hheld_ok :
      Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32LeadingFrameU32SendRefusalOptionRefused.held
        mem s = ok (some hd.u) := by
    unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32LeadingFrameU32SendRefusalOptionRefused.held
    have hnge_idx : ¬ (hd.idx >= s.reasm.count) := by have := hd.idxLt; scalar_tac
    simp only [hd.holdingEq, hnge_idx, ↓reduceIte, hss, bind_ok, hidx_ok, hd.unitOk, hv6_sl, hcast_sl, hd.heldOk]
  -- Under `restrictPmtuToTransportOrEchoReply`, releasing a held IPv6 datagram leaves the
  -- host and its PMTU table unchanged.
  obtain ⟨ev_comp, u', hstep_comp, hcomp_bel, hcomp_abv, hcomp_up, hcomp_dwn, hcomp_tm,
      hcomp_silent, hru_comp, hstep_drop, htr6_opt⟩ :
      ∃ ev_comp u',
        Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q ev_comp q_filt ∧
        r.below ev_comp = [] ∧ r.above ev_comp = [] ∧ r.up ev_comp = [u'] ∧ r.down ev_comp = [] ∧
        (r.time ev_comp = none ∨ r.time ev_comp = some s.host.now.val) ∧ ev_comp.Silent4 ∧
        ReadUp6 hd.u u' ∧
        Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.releaseHeld s.host.now.val hd.k) q_filt ∧
        (∀ pr' dg', hd.u = .Upward (.Transport pr' dg') →
          wire dg'.packet.val = wire hd.unit.val ∧ dg'.link = hd.cast ∧
          (∃ pr0 pos0, Accepted6 (hostOf c e4 e6 g4 g6) (wire hd.unit.val) pr0 pos0) ∧
          limit6 (wire hd.unit.val) ≤ U32.max) := by
    obtain ⟨sv, dv, iv, hk6⟩ := hd.kV6
    rcases hd.outcome with ⟨pr, rec6, hrecv, hno58, hru, htr_eq⟩ |
      ⟨pos, out, pr, x, hacc58, hrecv, hru, hans, _⟩
    · refine ⟨.completeReasm6 hd.k (wire hd.unit.val) (hd.cast != .Unicast) (.transport pr rec6),
        .upward (.transport pr rec6), ?_, rfl, rfl, rfl, rfl, Or.inl rfl, rfl, hru, ?_, ?_⟩
      · exact ⟨hd.r, hd.n, hd.z, hd.body, hd.code, hd.memQ, hd.kV6, hd.notAbandoned, hd.notTooLong,
          hd.finished, hd.reasmBody, hd.reasmEcn, hd.fullEq, hd.linkEq, hrecv, hno58,
          fun position kept => (Whole.Accepted6.not_fragment hrecv.choose_spec.1 position kept).elim, by simp [q_filt, hd.heldEq]⟩
      · refine ⟨hd.heldEq, hd.r, hd.n, hd.z, q.paths, q.pmtu4, hd.memQ, hd.finished,
          by simp [RfcFormIpReading.ipHostChoices], by simp [RfcFormIpReading.ipHostChoices], rfl⟩
      · intro pr' dg' hu_eq
        obtain ⟨hw, hc, hlim⟩ := htr_eq pr' dg' hu_eq
        obtain ⟨pos0, hacc0, _⟩ := hrecv
        exact ⟨hw, hc, ⟨pr, pos0, hacc0⟩, hlim⟩
    · have hout_ne_none : out ≠ .none := by
        intro h; rw [h] at hru
        cases hu : hd.u with
        | ProbeDue _ _ => rw [hu] at hru; cases hru
        | Upward up => rw [hu] at hru; cases up <;> cases hru
      have hup_eq : r.up (.completeReasmIcmp6 s.host.now.val hd.k (wire hd.unit.val) (hd.cast != .Unicast) out (.toUpperLayer pr x) []) = [.upward out] := by
        cases out with
        | none => exact absurd rfl hout_ne_none
        | transport _ _ | error _ _ => rfl
      refine ⟨.completeReasmIcmp6 s.host.now.val hd.k (wire hd.unit.val) (hd.cast != .Unicast) out (.toUpperLayer pr x) [],
        .upward out, ?_, rfl, rfl, hup_eq, rfl, Or.inr rfl, rfl, hru, ?_, ?_⟩
      · exact ⟨hd.r, hd.n, hd.z, hd.body, hd.code, hd.memQ, hd.kV6, hd.notAbandoned, hd.notTooLong,
          hd.finished, hd.reasmBody, hd.reasmEcn, hd.fullEq, hd.linkEq, hrecv, pos,
          q.paths, q.sent6Frag,
          hacc58, hans q s.host.now.val q.paths q.sent6 q.sent6Frag,
          by simp [q_filt, hd.heldEq]⟩
      · refine ⟨hd.heldEq, hd.r, hd.n, hd.z, q.paths, q.pmtu4, hd.memQ, hd.finished,
          by simp [RfcFormIpReading.ipHostChoices], by simp [RfcFormIpReading.ipHostChoices], rfl⟩
      · intro pr' dg' hu_eq
        exfalso
        rw [hu_eq] at hru
        cases out with
        | none => cases hru
        | error _ _ => cases hru
        | transport _ _ => cases hrecv
  have hrel_none : Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release mem s now none =
      ok { s with host := s.host, reasm := r' } := by
    unfold Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release
    have hlt_idx : hd.idx < s.reasm.count := hd.idxLt
    simp only [hd.holdingEq, hlt_idx, ↓reduceIte, bind_ok, hslot_ok, hd.unitOk, hrel_ok]
  have hrel_some_none : Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release mem s now (some none) =
      ok { s with host := s.host, reasm := r' } := by
    unfold Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release
    have hlt_idx : hd.idx < s.reasm.count := hd.idxLt
    simp only [hd.holdingEq, hlt_idx, ↓reduceIte, bind_ok, hslot_ok, hd.unitOk, hrel_ok]
  obtain ⟨hrun_compC, hH_comp⟩ := runs_snoc_nr hrunC hH hstep_comp
    (Whole.not_reconfig_of_below_nil (H := H) (ch := ipChoices) hcomp_bel hcomp_abv)
    (Whole.not_setsHost_of_above_nil (H := H) (ch := ipChoices) hcomp_abv) (.still hcomp_silent)
  have hrun_comp := hrun_compC.runs
  have hnow_comp : s.host.now.val = r.latest (l ++ [ev_comp]) := by
    rw [latest_append, ← hnow_eq]
    rcases hcomp_tm with htn | hts
    · rw [latest_singleton_none _ _ htn]; simp
    · rw [latest_singleton_some _ _ _ hts, Nat.max_self]
  constructor
  · let ev_drop : Whole.Ev := .releaseHeld s.host.now.val hd.k
    obtain ⟨hrun_dropC, hH_drop⟩ := runs_snoc_nr hrunC hH hstep_drop id id (.still rfl)
    have hrun_drop := hrun_dropC.runs
    have hkept_drop := kept_step (xs := [.released]) hrun_drop hkept
      (by simp [Machines.Calls.tookBelow, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
      (by simp [Machines.Calls.tookAbove, RfcFormIpReading.ipReading, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
      (by simp [Machines.Calls.ups, Machines.Calls.Ev.asUp, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
      (by simp [Machines.Calls.downs, Machines.Calls.Ev.asDown, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
    have hat_ev : r.At (r.clock l now) [ev_drop] := by
      intro x hx t' ht'; simp only [List.mem_singleton] at hx; subst hx
      simp only [r, ev_drop, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps, Option.some.injEq] at ht'
      rw [← ht', hclk_eq]
    have hnow_drop : s.host.now.val = r.latest (l ++ [ev_drop]) := by
      rw [latest_append, latest_singleton_some _ _ s.host.now.val rfl, ← hnow_eq, Nat.max_self]
    obtain ⟨es_c, q_c, hrel_c, hat_c, hon_c, -⟩ := IpRelPre.close (s := { s with host := s.host, reasm := r' }) hrun
      (held_sound hrun hd.memQ hd.finished hd.hostInv.sound)
      { runs := hrun_dropC, host := hH_drop, inv := hinv_r', v6_entries := hinv6_filt, kept := hkept_drop, now_eq := hnow_drop }
      hat_ev (Or.inr hclk_eq.symm)
    exact ⟨{ s with host := s.host, reasm := r' }, es_c, hrel_none, ⟨q_c, hrel_c⟩, hat_c, hon_c⟩
  · refine ⟨some hd.u, hheld_ok, fun x hx => ?_⟩
    injection hx with hx; subst hx
    have hkept_up := kept_step (xs := [.up (.record hd.u)]) hrun_comp hkept
      (by simp [Machines.Calls.tookBelow, r, hcomp_bel])
      (by simp [Machines.Calls.tookAbove, r, hcomp_abv])
      (by simp [Machines.Calls.ups, Machines.Calls.Ev.asUp, r, hcomp_up, readUp6_to_reading hd.u u' hru_comp])
      (by simp [Machines.Calls.downs, Machines.Calls.Ev.asDown, r, hcomp_dwn])
    have hat_ev : r.At (r.clock l now) [ev_comp] := by
      intro y hy t' ht'
      simp only [List.mem_singleton] at hy; subst hy
      rcases hcomp_tm with htn | hts
      · rw [htn] at ht'; cases ht'
      · rw [hts, Option.some.injEq] at ht'; rw [← ht', hclk_eq]
    have done : IpRelPre mem H c e4 e6 g4 g6 ct zeroOk { s with host := s.host, reasm := r' } (l ++ [ev_comp])
        (h ++ [.up (.record hd.u)]) q_filt :=
      { runs := hrun_compC, host := hH_comp, inv := hinv_r', v6_entries := hinv6_filt, kept := hkept_up, now_eq := hnow_comp }
    have start := held_sound hrun hd.memQ hd.finished hd.hostInv.sound
    constructor
    · obtain ⟨es_c, q_c, hrel_c, hat_c, hon_c, -⟩ := done.close hrun start hat_ev (Or.inr hclk_eq.symm)
      exact ⟨{ s with host := s.host, reasm := r' }, es_c, hrel_none, ⟨q_c, hrel_c⟩, hat_c, hon_c⟩
    · intro why hbu
      have upward : ∃ up, hd.u = .Upward up := by
        cases is : hd.u with
        | Upward up => exact ⟨up, rfl⟩
        | ProbeDue => rw [is] at hru_comp; cases hru_comp
      obtain ⟨s', es, ends, rel, at_, onTime⟩ := done.handed_back (now := s.host.now) hrun start (hclk_eq ▸ hat_ev) hbu upward
        le_rfl (fun _ _ _ => rfl) (call := fun _ which => v6.refused mem s.host s.host.now hd.cast hd.unit which) (fun pr d which is => by
          obtain ⟨hdg_w, hdg_cast, hacc0, -⟩ := htr6_opt pr d is
          rw [hdg_w, hdg_cast]
          exact v6_given_back hinv_r' hd.cast hd.unit which hacc0)
      rw [List.append_assoc] at rel
      rw [hclk_eq]
      rcases ends with ⟨pr, er, rfl, rfl⟩ | ⟨pr, d, which, h', is, names, called, rfl⟩
      · exact ⟨none, held_refused_is s (refusal := none) rfl, _, es, hrel_some_none, rel, at_, onTime⟩
      · refine ⟨some which, held_refused_is s names, _, es, ?_, rel, at_, onTime⟩
        have still := tick_still (mem := mem) hnow_ge
        show Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release mem s now (some (some which)) = _
        unfold Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release
        have hlt_idx : hd.idx < s.reasm.count := hd.idxLt
        simp only [hd.holdingEq, hlt_idx, ↓reduceIte, still, bind_ok, hslot_ok, hd.unitOk, hv6_sl, hcast_sl, hrel_ok]
        rw [Std.uncurry_apply_pair, called, bind_ok]


/-- Native held delivery, release and refusal retain stored fragment facts.
The run and current host invariant are supplied by the actual caller. -/
theorem heldThen_v6_stored
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128) {ct : Whole.State → Prop}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State} {l : List Whole.Ev} {h : List IpEv}
    (now : U64)
    {H : Whole.Hosts}
    (hrun : DrawsRun H ct (counterOf c) (hostIds s.host) l q)
    (hH : HostIs mem H q (hostOf c e4 e6 g4 g6))
    (hkept : Machines.Calls.Kept (Whole.wholeAnyIds4 H ipChoices) RfcFormIpReading.ipReading l h)
    (hnow_eq : s.host.now.val = (Whole.wholeAnyIds4 H ipChoices).latest l)
    (hnow_ge : min now.val (U64.max - 1) ≤ s.host.now.val)
    (hd : V6HeldStoredData mem c e4 e6 g4 g6 s q) :
    Machines.Calls.HeldThen
      (Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32LeadingFrameU32SendRefusalOptionRefused mem)
      (Whole.wholeAnyIds4 H ipChoices) RfcFormIpReading.ipBackUp
      (IpRelEntries mem H c e4 e6 g4 g6 ct (V6ZeroStored (protocolConfig6 (hostOf c e4 e6 g4 g6)))) s l h now :=
  heldThen_v6_entries mem c e4 e6 g4 g6 _ now hrun hH hkept hnow_eq hnow_ge hd hd.reasm6Stored

theorem heldThen_v6
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128) {ct : Whole.State → Prop}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State} {l : List Whole.Ev} {h : List IpEv}
    (now : U64)
    {H : Whole.Hosts}
    (hrun : DrawsRun H ct (counterOf c) (hostIds s.host) l q)
    (hH : HostIs mem H q (hostOf c e4 e6 g4 g6))
    (hkept : Machines.Calls.Kept (Whole.wholeAnyIds4 H ipChoices) RfcFormIpReading.ipReading l h)
    (hnow_eq : s.host.now.val = (Whole.wholeAnyIds4 H ipChoices).latest l)
    (hnow_ge : min now.val (U64.max - 1) ≤ s.host.now.val)
    (hd : V6HeldData mem c e4 e6 g4 g6 s q) :
    Machines.Calls.HeldThen
      (Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32LeadingFrameU32SendRefusalOptionRefused mem)
      (Whole.wholeAnyIds4 H ipChoices) RfcFormIpReading.ipBackUp
      (IpRelCore mem H c e4 e6 g4 g6 ct) s l h now :=
  heldThen_v6_entries mem c e4 e6 g4 g6 _ now hrun hH hkept hnow_eq hnow_ge hd.toV6HeldStoredData hd.reasm6Inv


theorem held_v6_onTime
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q q0 : Whole.State} {l0 es : List Whole.Ev}
    {H : Whole.Hosts}
    (hrun0 : IpLayerRuns.Runs H ipChoices l0 q0)
    (hsound0 : ∀ k r, (k, r) ∈ q0.reasm → (¬ ∃ n z, Finished r n z) → IpLayerRuns.Sound r)
    (hrun : IpLayerRuns.Runs H ipChoices (l0 ++ es) q) (hH : HostIs mem H q (hostOf c e4 e6 g4 g6))
    (hd : V6HeldData mem c e4 e6 g4 g6 s q) (t : Nat) (ht : t = s.host.now.val)
    (hat : (Whole.wholeAnyIds4 H ipChoices).At t es) :
    Machines.Calls.OnTime (Whole.wholeAnyIds4 H ipChoices) l0 es t t := by
  intro hrec
  obtain ⟨hlog, hno⟩ := not_overdue_of_recoverable_sound H l0 q0 hrun0 hsound0 t hrec
  obtain ⟨hlog', hno'⟩ := IpLayerRuns.onTime_extend hrun0 hrun hlog hno
    (fun e he => by
      cases hte : (Whole.wholeAnyIds4 H ipChoices).time e with
      | none => exact Or.inl rfl
      | some te => exact Or.inr (by rw [hat e he te hte]))
  obtain ⟨ev_comp, qN, hstep_comp, -, hinvN, hown_c, htm_c⟩ := V6HeldData.completed_step (H := H) hd t
  obtain ⟨hrun_comp, hH_comp⟩ := runsInit_snoc_nr hrun hH hstep_comp
    (Whole.not_reconfig_of_below_nil (H := H) (ch := ipChoices) hown_c.1 hown_c.2)
    (Whole.not_setsHost_of_above_nil (H := H) (ch := ipChoices) hown_c.2)
  obtain ⟨hlog2, hno2⟩ := IpLayerRuns.onTime_extend hrun hrun_comp hlog' hno'
    (es := [ev_comp]) (fun e he => by simp only [List.mem_singleton] at he; subst he; exact htm_c)
  obtain ⟨ext, hown, hfrom, hfin⟩ :=
    recoverable_of_not_overdue mem H c e4 e6 g4 g6 s _ qN hH_comp.now hrun_comp hinvN hlog2 t
      hno2
  refine ⟨ev_comp :: ext, ?_, ?_, by simpa [List.append_assoc] using hfin⟩
  · intro e he
    rcases List.mem_cons.mp he with rfl | h2
    · exact hown_c
    · exact hown e h2
  · intro e he t' ht'
    rcases List.mem_cons.mp he with rfl | h2
    · rcases htm_c with htn | hts
      · rw [htn] at ht'; cases ht'
      · rw [hts, Option.some.injEq] at ht'; omega
    · exact hfrom e h2 t' ht'

end IpLayerTop
