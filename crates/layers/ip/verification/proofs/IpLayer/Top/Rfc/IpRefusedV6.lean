import IpLayer.Lemmas.Id4.SixOwes
import IpLayer.Lemmas.RefusedCall
import IpLayer.Lemmas.ReportDropRuns
import IpLayer.Lemmas.SpecFields.WholeAnyIds4
import IpLayer.Top.Rfc.IpReadingBridge
import IpLayer.Top.Rfc.IpRelClose
import IpLayer.Lemmas.SpecFields.HostStep

/-! # Datagrams the IP layer refuses (`Ip.refused`, IPv4 and IPv6)

This file: `RefusedPost`, `ip_refused_v4`, `ip_refused_v6`, and the helpers they use. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerReassemble
open IpLayerSend IpLayerV4 IpLayerV6 IpLayerId4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
open scoped Classical

private theorem flatMap_drops_quiet {α β : Type} (drops : List α) :
    drops.flatMap (fun _ => ([] : List β)) = [] :=
  List.flatMap_eq_nil_iff.mpr (fun _ _ => rfl)

/-- `Ip.refused` takes the upper layer's refusal `why` of a record handed up, giving `s''`, related after
the events `es'` at the call's time, on time. -/
structure RefusedPost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (H : Whole.Hosts)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (ct : Whole.State → Prop)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (l : List Whole.Ev) (h : List IpEv) (now : U64)
    (why : fictionet_core.layer.PairRefusal
      (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      (fictionet_interface_datagrams.PortUnreachable
        (fictionet_interface_datagrams.Datagram (Slice U8))))
    (s'' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (es' : List Whole.Ev) : Prop where
  refused_eq : Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.refused
    mem s now why = ok s''
  rel : IpRelCore mem H c e4 e6 g4 g6 ct s'' (l ++ es') (h ++ [.above (.refusal why)])
  at_clock : (Whole.wholeAnyIds4 H ipChoices).At
    ((Whole.wholeAnyIds4 H ipChoices).clock l now) es'
  on_time : Machines.Calls.OnTime (Whole.wholeAnyIds4 H ipChoices) l es'
    ((Whole.wholeAnyIds4 H ipChoices).clock l now)
    ((Whole.wholeAnyIds4 H ipChoices).clock l now)

theorem ip_refused_v4
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) {H : Whole.Hosts}
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128) {ct : Whole.State → Prop}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {l : List Whole.Ev} {h : List IpEv}
    (now : U64)
    (u : fictionet_interface_datagrams.Up
      (fictionet_interface_datagrams.Datagram (Slice U8))
      (fictionet_interface_datagrams.Errored (Slice U8)))
    (hrel : IpRelCore mem H c e4 e6 g4 g6 ct s l h)
    (htr : ∀ pr d, u = .Upward (.Transport pr d) → 0 < d.packet.length ∧ byteAt (wire d.packet.val) 0 / 16 = 4)
    (herr_now : ∀ pr e, u = .Upward (.Error pr e) → min now.val (U64.max - 1) ≤ s.host.now.val)
    (hupward : ∃ up, u = .Upward up)
    (why : fictionet_core.layer.PairRefusal
      (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      (fictionet_interface_datagrams.PortUnreachable
        (fictionet_interface_datagrams.Datagram (Slice U8))))
    (hbu : RfcFormIpReading.ipBackUp why u) :
    ∃ s'' es', RefusedPost mem H c e4 e6 g4 g6 ct s l h now why s'' es' := by
  obtain ⟨q, hrq⟩ := hrel
  have hrunC := hrq.runs
  have hrun := hrq.runsInit
  have hinv := hrq.inv
  have hinv6 := hrq.v6_entries
  have hkept := hrq.kept
  have hnow_eq := hrq.now_eq
  set r := Whole.wholeAnyIds4 H ipChoices
  have hclk : r.clock l now = max (min now.val (U64.max - 1)) s.host.now.val := by
    simp only [Machines.Rfc.clock, Machines.callTime, r, hnow_eq]
  rcases hbu with rfl | ⟨pr, d, rfl, rfl⟩
  · rcases hupward with ⟨up, rfl⟩
    cases up with
    | Error pr e =>
        have hle := herr_now pr e rfl
        have hclk_eq : r.clock l now = s.host.now.val := by rw [hclk]; omega
        let ev' : Whole.Ev := .errorBack pr.val (RfcFormIpReading.ipErrorOf e)
        have hstep : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q ev' q :=
          rfl
        obtain ⟨hrun'C, hrun'CH⟩ := hrq.snoc hstep (by not_reconfig) (by not_sets_host) (IdsStep.still rfl)
        have hrun' := hrun'C.runs
        have hkept' := kept_step (xs := [.above (.refusal (.Neither (.Upward (.Error pr e))))]) hrun' hkept
          (by simp [Machines.Calls.tookBelow, ev', Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
          (by simp [Machines.Calls.tookAbove, RfcFormIpReading.ipReading, ev', Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
          (by simp [Machines.Calls.ups, Machines.Calls.Ev.asUp, ev', Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
          (by simp [Machines.Calls.downs, Machines.Calls.Ev.asDown, ev', Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
        have hat_ev : r.At (r.clock l now) [ev'] := by
          intro x hx t' ht'
          simp only [List.mem_singleton] at hx; subst hx
          simp [r, ev', Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps] at ht'
        have hnow_c : s.host.now.val = r.latest (l ++ [ev']) := by
          rw [latest_append, latest_singleton_none _ _ rfl, ← hnow_eq, Nat.max_zero]
        obtain ⟨es_c, q_c, hrel_c, hat_c, hon_c, -⟩ := IpRelPre.close (s := s) hrun
          (fun k r hm _ => hinv.sound k r hm)
          { runs := hrun'C, host := hrun'CH, inv := hinv, v6_entries := hinv6, kept := hkept', now_eq := hnow_c } hat_ev
          (Or.inr hclk_eq.symm)
        exact ⟨s, es_c,
          { refused_eq := refused_error .., rel := ⟨q_c, hrel_c⟩, at_clock := hat_c, on_time := hon_c }⟩
    | Transport pr d =>
        obtain ⟨hpos, hv4⟩ := htr pr d rfl
        obtain ⟨eff, h_tick, htickPost⟩ := host_tick_val mem s.host now
        have htick_ok := htickPost.run; have heff_v := htickPost.eff_val
        have htick_eq := htickPost.host_eq
        subst htick_eq
        have heff_ge : s.host.now.val ≤ eff.val := by omega
        have hinv_t := ipInv_with_now hinv eff heff_ge (by have := hinv.nowBelowMax; omega)
        obtain ⟨b0, ver, hrv⟩ := ip_refused_version d.packet hpos
        have hempty := hrv.not_empty
        have hb0_ok := hrv.first_eq
        have hver_ok := hrv.shift_eq
        have hver_val := hrv.ver_val
        have hver_ne6 : ver ≠ 6#u8 := by
          have h6v : (6#u8).val = 6 := rfl
          intro h6; rw [h6, h6v] at hver_val; omega
        obtain ⟨h', owe, left, drops, hrefused⟩ :=
          v4_refused_spec mem c e4 e6 g4 g6 { s with host := { s.host with now := eff } } q hinv_t
            eff (r.clock l now) d.link d.packet .Protocol
        have hrf_ok := hrefused.run
        have hinv' := hrefused.inv
        have fixed : (Machines.callNow eff).val ≤ eff.val := by
          rw [Machines.callNow_val]; exact Nat.min_le_left _ _
        have hnow' : h'.now.val = eff.val := by
          rw [hrefused.clock, Nat.max_eq_right fixed]
          split <;> rfl
        have hrf_full :
            Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.refused
              mem s now (.Neither (.Upward (.Transport pr d))) = ok { s with host := h' } :=
          ip_refused_step mem s now eff _ h' _ d .Protocol b0 ver rfl htick_ok hempty hb0_ok hver_ok
            (by simp only [hver_ne6, ↓reduceIte, hrf_ok])
        let ev' : Whole.Ev := .handBack4 (r.clock l now) (wire d.packet.val) (castOf d.link) .noTransport owe
        let events := drops.map (Whole.Ev.outTooBig (r.clock l now)) ++ [ev']
        have ids := (IdsRun.queue_drops (ids := hostIds s.host) hrefused.prefix_run).snoc hrefused.step
          (hrefused.ids.after (IpLayerId4.hostIds_idle (host := s.host) rfl heff_ge))
        obtain ⟨hrun'C, hrun'CH⟩ := runs_append_steps hrq.runs hrq.host ids
          (fun x member => by
            rcases List.mem_append.mp member with dropped | last
            · obtain ⟨_, _, rfl⟩ := List.mem_map.mp dropped; not_reconfig
            · obtain rfl := List.mem_singleton.mp last; dsimp only [ev']; not_reconfig)
          (fun x member => by
            rcases List.mem_append.mp member with dropped | last
            · obtain ⟨_, _, rfl⟩ := List.mem_map.mp dropped; not_sets_host
            · obtain rfl := List.mem_singleton.mp last; dsimp only [ev']; not_sets_host)
        have retained := (IpLayerFrontFitting.outTooBig_runs hrefused.prefix_run drops rfl).2.2
        have same : left.reasm = q.reasm := by rw [retained]
        have hinv6' := same.symm ▸ hinv6
        have hrun' := hrun'C.runs
        have hkept' := kept_step (xs := [.above (.refusal (.Neither (.Upward (.Transport pr d))))]) hrun' hkept
          (by simp [List.flatMap_append, List.flatMap_map, Machines.Calls.tookBelow, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
          (by simp [List.flatMap_append, List.flatMap_map, Machines.Calls.tookAbove, RfcFormIpReading.ipReading, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps, ipWire_eq_wire, ipCastOf_eq])
          (by
            simp [List.flatMap_append, List.flatMap_map, Machines.Calls.ups, Machines.Calls.Ev.asUp,
              Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps, flatMap_drops_quiet])
          (by
            simp [List.flatMap_append, List.flatMap_map, Machines.Calls.downs, Machines.Calls.Ev.asDown,
              Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps, flatMap_drops_quiet])
        have times (x : Whole.Ev) (member : x ∈ events) : r.time x = some (r.clock l now) := by
          rcases List.mem_append.mp member with first | last
          · obtain ⟨_, _, rfl⟩ := List.mem_map.mp first
            rfl
          · obtain rfl := List.mem_singleton.mp last
            rfl
        have final : ev' ∈ events := List.mem_append_right _ (List.mem_singleton.mpr rfl)
        have hat_ev : r.At (r.clock l now) events := by
          intro x member tick time
          rw [times x member, Option.some.injEq] at time
          exact time.symm
        have hnow_c : ({ s with host := h' }).host.now.val = r.latest (l ++ events) := by
          show h'.now.val = r.latest (l ++ events)
          rw [hnow', latest_append, latest_all_some _ _ _ times (fun none_ => by rw [none_] at final; cases final), ← hnow_eq, hclk]
          omega
        obtain ⟨es_c, q_c, hrel_c, hat_c, hon_c, -⟩ := IpRelPre.close (s := { s with host := h' }) hrun
          (fun k r hm _ => hinv.sound k r hm)
          { runs := hrun'C, host := hrun'CH, inv := hinv', v6_entries := hinv6', kept := hkept', now_eq := hnow_c } hat_ev
          (Or.inr (now_of_timed hnow_c hat_ev ⟨ev', final, times ev' final⟩
            (latest_le_clock r l now)))
        exact ⟨{ s with host := h' }, es_c,
          { refused_eq := hrf_full, rel := ⟨q_c, hrel_c⟩, at_clock := hat_c, on_time := hon_c }⟩
  · obtain ⟨hpos, hv4⟩ := htr pr d rfl
    obtain ⟨eff, h_tick, htickPost⟩ := host_tick_val mem s.host now
    have htick_ok := htickPost.run; have heff_v := htickPost.eff_val
    have htick_eq := htickPost.host_eq
    subst htick_eq
    have heff_ge : s.host.now.val ≤ eff.val := by omega
    have hinv_t := ipInv_with_now hinv eff heff_ge (by have := hinv.nowBelowMax; omega)
    obtain ⟨b0, ver, hrv⟩ := ip_refused_version d.packet hpos
    have hempty := hrv.not_empty
    have hb0_ok := hrv.first_eq
    have hver_ok := hrv.shift_eq
    have hver_val := hrv.ver_val
    have hver_ne6 : ver ≠ 6#u8 := by
      have h6v : (6#u8).val = 6 := rfl
      intro h6; rw [h6, h6v] at hver_val; omega
    obtain ⟨h', owe, left, drops, hrefused⟩ :=
      v4_refused_spec mem c e4 e6 g4 g6 { s with host := { s.host with now := eff } } q hinv_t
        eff (r.clock l now) d.link d.packet .Port
    have hrf_ok := hrefused.run
    have hinv' := hrefused.inv
    have fixed : (Machines.callNow eff).val ≤ eff.val := by
      rw [Machines.callNow_val]; exact Nat.min_le_left _ _
    have hnow' : h'.now.val = eff.val := by
      rw [hrefused.clock, Nat.max_eq_right fixed]
      split <;> rfl
    have hrf_full :
        Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.refused
          mem s now (.Refused ⟨d⟩) = ok { s with host := h' } :=
      ip_refused_step mem s now eff _ h' _ d .Port b0 ver rfl htick_ok hempty hb0_ok hver_ok
        (by simp only [hver_ne6, ↓reduceIte, hrf_ok])
    let ev' : Whole.Ev := .handBack4 (r.clock l now) (wire d.packet.val) (castOf d.link) .noPort owe
    let events := drops.map (Whole.Ev.outTooBig (r.clock l now)) ++ [ev']
    have ids := (IdsRun.queue_drops (ids := hostIds s.host) hrefused.prefix_run).snoc hrefused.step
      (hrefused.ids.after (IpLayerId4.hostIds_idle (host := s.host) rfl heff_ge))
    obtain ⟨hrun'C, hrun'CH⟩ := runs_append_steps hrq.runs hrq.host ids
      (fun x member => by
        rcases List.mem_append.mp member with dropped | last
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp dropped; not_reconfig
        · obtain rfl := List.mem_singleton.mp last; dsimp only [ev']; not_reconfig)
      (fun x member => by
        rcases List.mem_append.mp member with dropped | last
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp dropped; not_sets_host
        · obtain rfl := List.mem_singleton.mp last; dsimp only [ev']; not_sets_host)
    have retained := (IpLayerFrontFitting.outTooBig_runs hrefused.prefix_run drops rfl).2.2
    have same : left.reasm = q.reasm := by rw [retained]
    have hinv6' := same.symm ▸ hinv6
    have hrun' := hrun'C.runs
    have hkept' := kept_step (xs := [.above (.refusal (.Refused ⟨d⟩))]) hrun' hkept
      (by simp [List.flatMap_append, List.flatMap_map, Machines.Calls.tookBelow, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
      (by simp [List.flatMap_append, List.flatMap_map, Machines.Calls.tookAbove, RfcFormIpReading.ipReading, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps, ipWire_eq_wire, ipCastOf_eq])
      (by
            simp [List.flatMap_append, List.flatMap_map, Machines.Calls.ups, Machines.Calls.Ev.asUp,
              Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps, flatMap_drops_quiet])
      (by
            simp [List.flatMap_append, List.flatMap_map, Machines.Calls.downs, Machines.Calls.Ev.asDown,
              Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps, flatMap_drops_quiet])
    have times (x : Whole.Ev) (member : x ∈ events) : r.time x = some (r.clock l now) := by
      rcases List.mem_append.mp member with first | last
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp first
        rfl
      · obtain rfl := List.mem_singleton.mp last
        rfl
    have final : ev' ∈ events := List.mem_append_right _ (List.mem_singleton.mpr rfl)
    have hat_ev : r.At (r.clock l now) events := by
      intro x member tick time
      rw [times x member, Option.some.injEq] at time
      exact time.symm
    have hnow_c : ({ s with host := h' }).host.now.val = r.latest (l ++ events) := by
      show h'.now.val = r.latest (l ++ events)
      rw [hnow', latest_append, latest_all_some _ _ _ times (fun none_ => by rw [none_] at final; cases final), ← hnow_eq, hclk]
      omega
    obtain ⟨es_c, q_c, hrel_c, hat_c, hon_c, -⟩ := IpRelPre.close (s := { s with host := h' }) hrun
      (fun k r hm _ => hinv.sound k r hm)
      { runs := hrun'C, host := hrun'CH, inv := hinv', v6_entries := hinv6', kept := hkept', now_eq := hnow_c } hat_ev
      (Or.inr (now_of_timed hnow_c hat_ev ⟨ev', final, times ev' final⟩
        (latest_le_clock r l now)))
    exact ⟨{ s with host := h' }, es_c,
      { refused_eq := hrf_full, rel := ⟨q_c, hrel_c⟩, at_clock := hat_c, on_time := hon_c }⟩

theorem ip_refused_v6
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) {H : Whole.Hosts}
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128) {ct : Whole.State → Prop}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {l : List Whole.Ev} {h : List IpEv}
    (now : U64)
    (u : fictionet_interface_datagrams.Up
      (fictionet_interface_datagrams.Datagram (Slice U8))
      (fictionet_interface_datagrams.Errored (Slice U8)))
    (hrel : IpRelCore mem H c e4 e6 g4 g6 ct s l h)
    (htr : ∀ pr d, u = .Upward (.Transport pr d) →
      40 ≤ d.packet.length ∧ byteAt (wire d.packet.val) 0 / 16 = 6 ∧
      (∃ pos, Accepted6 (hostOf c e4 e6 g4 g6) (wire d.packet.val) pr.val pos) ∧
      limit6 (wire d.packet.val) ≤ U32.max)
    (herr_now : ∀ pr e, u = .Upward (.Error pr e) → min now.val (U64.max - 1) ≤ s.host.now.val)
    (hupward : ∃ up, u = .Upward up)
    (why : fictionet_core.layer.PairRefusal
      (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      (fictionet_interface_datagrams.PortUnreachable
        (fictionet_interface_datagrams.Datagram (Slice U8))))
    (hbu : RfcFormIpReading.ipBackUp why u) :
    ∃ s'' es', RefusedPost mem H c e4 e6 g4 g6 ct s l h now why s'' es' := by
  obtain ⟨q, hrq⟩ := hrel
  have hrunC := hrq.runs
  have hrun := hrq.runsInit
  have hinv := hrq.inv
  have hinv6 := hrq.v6_entries
  have hkept := hrq.kept
  have hnow_eq := hrq.now_eq
  set r := Whole.wholeAnyIds4 H ipChoices
  have hclk : r.clock l now = max (min now.val (U64.max - 1)) s.host.now.val := by
    simp only [Machines.Rfc.clock, Machines.callTime, r, hnow_eq]
  rcases hbu with rfl | ⟨pr, d, rfl, rfl⟩
  · rcases hupward with ⟨up, rfl⟩
    cases up with
    | Error pr e =>
        have hle := herr_now pr e rfl
        have hclk_eq : r.clock l now = s.host.now.val := by rw [hclk]; omega
        let ev' : Whole.Ev := .errorBack pr.val (RfcFormIpReading.ipErrorOf e)
        have hstep : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q ev' q :=
          rfl
        obtain ⟨hrun'C, hrun'CH⟩ := hrq.snoc hstep (by not_reconfig) (by not_sets_host) (IdsStep.still rfl)
        have hrun' := hrun'C.runs
        have hkept' := kept_step (xs := [.above (.refusal (.Neither (.Upward (.Error pr e))))]) hrun' hkept
          (by simp [Machines.Calls.tookBelow, ev', Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
          (by simp [Machines.Calls.tookAbove, RfcFormIpReading.ipReading, ev', Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
          (by simp [Machines.Calls.ups, Machines.Calls.Ev.asUp, ev', Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
          (by simp [Machines.Calls.downs, Machines.Calls.Ev.asDown, ev', Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
        have hat_ev : r.At (r.clock l now) [ev'] := by
          intro x hx t' ht'
          simp only [List.mem_singleton] at hx; subst hx
          simp [r, ev', Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps] at ht'
        have hnow_c : s.host.now.val = r.latest (l ++ [ev']) := by
          rw [latest_append, latest_singleton_none _ _ rfl, ← hnow_eq, Nat.max_zero]
        obtain ⟨es_c, q_c, hrel_c, hat_c, hon_c, -⟩ := IpRelPre.close (s := s) hrun
          (fun k r hm _ => hinv.sound k r hm)
          { runs := hrun'C, host := hrun'CH, inv := hinv, v6_entries := hinv6, kept := hkept', now_eq := hnow_c } hat_ev
          (Or.inr hclk_eq.symm)
        exact ⟨s, es_c,
          { refused_eq := refused_error .., rel := ⟨q_c, hrel_c⟩, at_clock := hat_c, on_time := hon_c }⟩
    | Transport pr d =>
        obtain ⟨h40, hv6, hacc, -⟩ := htr pr d rfl
        obtain ⟨eff, h_tick, htickPost⟩ := host_tick_val mem s.host now
        have htick_ok := htickPost.run; have heff_v := htickPost.eff_val
        have htick_eq := htickPost.host_eq
        subst htick_eq
        have heff_ge : s.host.now.val ≤ eff.val := by omega
        have hinv_t := ipInv_with_now hinv eff heff_ge (by have := hinv.nowBelowMax; omega)
        obtain ⟨b0, ver, hrv⟩ := ip_refused_version d.packet (by omega)
        have hempty := hrv.not_empty
        have hb0_ok := hrv.first_eq
        have hver_ok := hrv.shift_eq
        have hver_val := hrv.ver_val
        have hver_eq6 : ver = 6#u8 := UScalar.eq_of_val_eq (by rw [hver_val, hv6]; rfl)
        obtain ⟨h', owe, left, q', drops, hrf⟩ :=
          v6_refused_spec mem c e4 e6 g4 g6 { s with host := { s.host with now := eff } } q eff
            d.link d.packet .Protocol hinv_t rfl ⟨pr.val, hacc⟩
        have hrf_full :
            Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.refused
              mem s now (.Neither (.Upward (.Transport pr d))) = ok { s with host := h' } :=
          ip_refused_step mem s now eff _ h' _ d .Protocol b0 ver rfl htick_ok hempty hb0_ok hver_ok
            (by simp only [hver_eq6, ↓reduceIte, hrf.refused_ok])
        let ev' : Whole.Ev := .handBack6 eff.val (wire d.packet.val) (castOf d.link) .noTransport owe
        let events := drops.map (Whole.Ev.outTooBig eff.val) ++ [ev']
        have ids := (IdsRun.queue_drops (c := c) (ids := hostIds s.host) hrf.prefix_run).snoc hrf.step
          (.six hrf.step trivial (IpLayerId4.hostIds_idle (host := s.host) hrf.core.ident4 (by rw [hrf.core.now_eq]; exact heff_ge)))
        obtain ⟨hrun'C, hrun'CH⟩ := runs_append_steps hrq.runs hrq.host ids
          (fun x member => by
            rcases List.mem_append.mp member with dropped | last
            · obtain ⟨_, _, rfl⟩ := List.mem_map.mp dropped; not_reconfig
            · obtain rfl := List.mem_singleton.mp last; dsimp only [ev']; not_reconfig)
          (fun x member => by
            rcases List.mem_append.mp member with dropped | last
            · obtain ⟨_, _, rfl⟩ := List.mem_map.mp dropped; not_sets_host
            · obtain rfl := List.mem_singleton.mp last; dsimp only [ev']; not_sets_host)
        have hrun' := hrun'C.runs
        have hinv6' := hrf.reasm.symm ▸ hinv6
        have hkept' := kept_step (xs := [.above (.refusal (.Neither (.Upward (.Transport pr d))))]) hrun' hkept
          (by simp [List.flatMap_append, List.flatMap_map, Machines.Calls.tookBelow, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
          (by simp [List.flatMap_append, List.flatMap_map, Machines.Calls.tookAbove, RfcFormIpReading.ipReading, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps, ipWire_eq_wire, ipCastOf_eq])
          (by
            simp [List.flatMap_append, List.flatMap_map, Machines.Calls.ups, Machines.Calls.Ev.asUp,
              Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps, flatMap_drops_quiet])
          (by
            simp [List.flatMap_append, List.flatMap_map, Machines.Calls.downs, Machines.Calls.Ev.asDown,
              Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps, flatMap_drops_quiet])
        have hnow' : h'.now.val = eff.val := by
          have := hrf.core.now_eq; rw [this]
        have heff_clk : eff.val = r.clock l now := by rw [hclk, heff_v]; omega
        have times (x : Whole.Ev) (member : x ∈ events) : r.time x = some eff.val := by
          rcases List.mem_append.mp member with first | last
          · obtain ⟨_, _, rfl⟩ := List.mem_map.mp first
            rfl
          · obtain rfl := List.mem_singleton.mp last
            rfl
        have final : ev' ∈ events := List.mem_append_right _ (List.mem_singleton.mpr rfl)
        have hat_ev : r.At (r.clock l now) events := by
          intro x member tick time
          rw [times x member, Option.some.injEq] at time
          exact time.symm.trans heff_clk
        have hnow_c : ({ s with host := h' }).host.now.val = r.latest (l ++ events) := by
          show h'.now.val = r.latest (l ++ events)
          rw [hnow', latest_append, latest_all_some _ _ _ times (fun none_ => by rw [none_] at final; cases final), ← hnow_eq]
          omega
        obtain ⟨es_c, q_c, hrel_c, hat_c, hon_c, -⟩ := IpRelPre.close (s := { s with host := h' }) hrun
          (fun k r hm _ => hinv.sound k r hm)
          { runs := hrun'C, host := hrun'CH, inv := hrf.inv, v6_entries := hinv6', kept := hkept', now_eq := hnow_c } hat_ev
          (Or.inr (now_of_timed hnow_c hat_ev ⟨ev', final, (times ev' final).trans (congrArg some heff_clk)⟩
            (latest_le_clock r l now)))
        exact ⟨{ s with host := h' }, es_c,
          { refused_eq := hrf_full, rel := ⟨q_c, hrel_c⟩, at_clock := hat_c, on_time := hon_c }⟩
  · obtain ⟨h40, hv6, hacc, -⟩ := htr pr d rfl
    obtain ⟨eff, h_tick, htickPost⟩ := host_tick_val mem s.host now
    have htick_ok := htickPost.run; have heff_v := htickPost.eff_val
    have htick_eq := htickPost.host_eq
    subst htick_eq
    have heff_ge : s.host.now.val ≤ eff.val := by omega
    have hinv_t := ipInv_with_now hinv eff heff_ge (by have := hinv.nowBelowMax; omega)
    obtain ⟨b0, ver, hrv⟩ := ip_refused_version d.packet (by omega)
    have hempty := hrv.not_empty
    have hb0_ok := hrv.first_eq
    have hver_ok := hrv.shift_eq
    have hver_val := hrv.ver_val
    have hver_eq6 : ver = 6#u8 := UScalar.eq_of_val_eq (by rw [hver_val, hv6]; rfl)
    obtain ⟨h', owe, left, q', drops, hrf⟩ :=
      v6_refused_spec mem c e4 e6 g4 g6 { s with host := { s.host with now := eff } } q eff
        d.link d.packet .Port hinv_t rfl ⟨pr.val, hacc⟩
    have hrf_full :
        Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.refused
          mem s now (.Refused ⟨d⟩) = ok { s with host := h' } :=
      ip_refused_step mem s now eff _ h' _ d .Port b0 ver rfl htick_ok hempty hb0_ok hver_ok
        (by simp only [hver_eq6, ↓reduceIte, hrf.refused_ok])
    let ev' : Whole.Ev := .handBack6 eff.val (wire d.packet.val) (castOf d.link) .noPort owe
    let events := drops.map (Whole.Ev.outTooBig eff.val) ++ [ev']
    have ids := (IdsRun.queue_drops (c := c) (ids := hostIds s.host) hrf.prefix_run).snoc hrf.step
      (.six hrf.step trivial (IpLayerId4.hostIds_idle (host := s.host) hrf.core.ident4 (by rw [hrf.core.now_eq]; exact heff_ge)))
    obtain ⟨hrun'C, hrun'CH⟩ := runs_append_steps hrq.runs hrq.host ids
      (fun x member => by
        rcases List.mem_append.mp member with dropped | last
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp dropped; not_reconfig
        · obtain rfl := List.mem_singleton.mp last; dsimp only [ev']; not_reconfig)
      (fun x member => by
        rcases List.mem_append.mp member with dropped | last
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp dropped; not_sets_host
        · obtain rfl := List.mem_singleton.mp last; dsimp only [ev']; not_sets_host)
    have hrun' := hrun'C.runs
    have hinv6' := hrf.reasm.symm ▸ hinv6
    have hkept' := kept_step (xs := [.above (.refusal (.Refused ⟨d⟩))]) hrun' hkept
      (by simp [List.flatMap_append, List.flatMap_map, Machines.Calls.tookBelow, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
      (by simp [List.flatMap_append, List.flatMap_map, Machines.Calls.tookAbove, RfcFormIpReading.ipReading, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps, ipWire_eq_wire, ipCastOf_eq])
      (by
            simp [List.flatMap_append, List.flatMap_map, Machines.Calls.ups, Machines.Calls.Ev.asUp,
              Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps, flatMap_drops_quiet])
      (by
            simp [List.flatMap_append, List.flatMap_map, Machines.Calls.downs, Machines.Calls.Ev.asDown,
              Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps, flatMap_drops_quiet])
    have hnow' : h'.now.val = eff.val := by
      have := hrf.core.now_eq; rw [this]
    have heff_clk : eff.val = r.clock l now := by rw [hclk, heff_v]; omega
    have times (x : Whole.Ev) (member : x ∈ events) : r.time x = some eff.val := by
      rcases List.mem_append.mp member with first | last
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp first
        rfl
      · obtain rfl := List.mem_singleton.mp last
        rfl
    have final : ev' ∈ events := List.mem_append_right _ (List.mem_singleton.mpr rfl)
    have hat_ev : r.At (r.clock l now) events := by
      intro x member tick time
      rw [times x member, Option.some.injEq] at time
      exact time.symm.trans heff_clk
    have hnow_c : ({ s with host := h' }).host.now.val = r.latest (l ++ events) := by
      show h'.now.val = r.latest (l ++ events)
      rw [hnow', latest_append, latest_all_some _ _ _ times (fun none_ => by rw [none_] at final; cases final), ← hnow_eq]
      omega
    obtain ⟨es_c, q_c, hrel_c, hat_c, hon_c, -⟩ := IpRelPre.close (s := { s with host := h' }) hrun
      (fun k r hm _ => hinv.sound k r hm)
      { runs := hrun'C, host := hrun'CH, inv := hrf.inv, v6_entries := hinv6', kept := hkept', now_eq := hnow_c } hat_ev
      (Or.inr (now_of_timed hnow_c hat_ev ⟨ev', final, (times ev' final).trans (congrArg some heff_clk)⟩
        (latest_le_clock r l now)))
    exact ⟨{ s with host := h' }, es_c,
      { refused_eq := hrf_full, rel := ⟨q_c, hrel_c⟩, at_clock := hat_c, on_time := hon_c }⟩

end IpLayerTop
