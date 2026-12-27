import IpLayer.Lemmas.SpecFields.WholeAnyIds4
import IpLayer.Top.Rfc.ArrivalPre
import IpLayer.Top.Rfc.Hosts
import IpLayer.Lemmas.Age
import IpLayer.Step.PathReport4
import IpLayer.Step.PathReport6

/-! # A transport's report of a path it validated (`Ip::path_too_big`) meets `rfc/ip`

`call_path_too_big`: the `call` clause of `Machines.Calls.MeetsRfc` for `IpCall.pathTooBig`: the
learned estimates are aged to the clock, and the report is taken as `rfc/ip`'s `pathTooBig`
event (RFC 1191, RFC 8201). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerReassemble
open IpLayerSend IpLayerV4 IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
open scoped Classical

/-- A transport's report of a path it validated, taken at `now` (`Ip::path_too_big`). -/
theorem call_path_too_big (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (H : Whole.Hosts)
    (c₀ : Config) (e4 : List Cidr4) (g4 : List U32) (g6 : List U128) {ct : Whole.State → Prop}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {l : List Whole.Ev}
    {h : List IpEv} (now : U64) (t : fictionet_interface_datagrams.TooBig)
    (hrel : IpRelHosts mem H c₀ e4 g4 g6 ct s l h) :
    ∃ s' es, Ip.path_too_big mem s now t = ok s' ∧
      IpRelHosts mem H c₀ e4 g4 g6 ct s' (l ++ es)
        (h ++ [.above (.call (.pathTooBig t)), .up (.answer .taken)]) ∧
      (Whole.wholeAnyIds4 H ipChoices).At ((Whole.wholeAnyIds4 H ipChoices).clock l now) es ∧
      Machines.Calls.OnTime (Whole.wholeAnyIds4 H ipChoices) l es ((Whole.wholeAnyIds4 H ipChoices).clock l now)
        ((Whole.wholeAnyIds4 H ipChoices).clock l now) := by
  set r := Whole.wholeAnyIds4 H ipChoices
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
  obtain ⟨eff, h_tick, htickPost⟩ := host_tick_val mem s.host now
  have htick_ok := htickPost.run
  have heff_v := htickPost.eff_val
  have htick_eq := htickPost.host_eq
  subst htick_eq
  have heff_ge : s.host.now.val ≤ eff.val := by omega
  have heff_clk : eff.val = r.clock l now := by rw [hclk, heff_v]; omega
  have hinvT := ipInv_with_now hinv eff heff_ge (by have := hinv.nowBelowMax; omega)
  have hnowT : min now.val (U64.max - 1) ≤ eff.val := by omega
  obtain ⟨eva, qa, A⟩ := IpLayerAge.ip_age hinvT eff.val (by rw [hrq.aged]; exact heff_ge) (Nat.le_refl _)
  obtain ⟨k4, k6, hevA⟩ := A.is_age
  have htickT : Host.tick mem { s.host with now := eff } now = ok (eff, { s.host with now := eff }) := by
    rw [host_tick_spec]
    have hng : ¬ (callNow now > eff) := fun hgt => by
      have h1 : eff.val < (callNow now).val := hgt
      rw [callNow_val] at h1
      omega
    simp [hng]
  have hsame : Ip.path_too_big mem s now t =
      Ip.path_too_big mem { s with host := { s.host with now := eff } } now t := by
    unfold Ip.path_too_big
    rw [htick_ok, htickT]
  have hfam : ∃ s' q', Ip.path_too_big mem { s with host := { s.host with now := eff } } now t = ok s' ∧
      s'.host.now = eff ∧ s'.host.ident4 = s.host.ident4 ∧
      Whole.Step (hostOf c e4 e6 g4 g6) ipChoices qa
        (.pathTooBig eff.val (RfcFormIpReading.ipReportOf t)) q' ∧
      IpInv mem c e4 e6 g4 g6 s' q' ∧ q'.reasm = qa.reasm ∧ q'.aged = qa.aged := by
    cases hdest : t.destination with
    | V4 d => exact IpLayerPathReport.path_report_v4 mem c e4 e6 g4 g6 _ qa now t d hdest A.inv A.aged_eq hnowT
    | V6 d => exact IpLayerPathReport.path_report_v6 mem c e4 e6 g4 g6 _ qa now t d hdest A.inv A.aged_eq hnowT
  obtain ⟨s', q', hrunT, hnow', same, hstepP, hinv', hreasm', haged'⟩ := hfam
  let evp : Whole.Ev := .pathTooBig eff.val (RfcFormIpReading.ipReportOf t)
  have hrunA := runs_snoc_nr hrunC hHq A.step
    (Whole.not_reconfig_of_below_nil (H := H) (ch := ipChoices) A.below_nil A.above_nil)
    (Whole.not_setsHost_of_above_nil (H := H) (ch := ipChoices) A.above_nil)
    (.silent A.silent4 (IpLayerId4.hostIds_idle (host := s.host) (host' := { s.host with now := eff }) rfl heff_ge))
  have hrunP := runs_snoc_nr hrunA.1 hrunA.2 hstepP id id (.kept rfl same hnow')
  have hrun'C : DrawsRun H ct (IpLayerId4.counterOf c) (IpLayerId4.hostIds s'.host)
      (l ++ [eva, evp]) q' := by
    rw [show l ++ [eva, evp] = (l ++ [eva]) ++ [evp] by simp]
    exact hrunP.1
  have hrun'CH := hrunP.2
  have hrun' := hrun'C.runs
  have hkept' := kept_step (xs := [.above (.call (.pathTooBig t)), .up (.answer .taken)]) hrun' hkept
    (by simp [Machines.Calls.tookBelow, hevA, evp, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
    (by simp [Machines.Calls.tookAbove, RfcFormIpReading.ipReading, hevA, evp, Whole.wholeAnyIds4, Whole.whole,
          Machines.Rfc.ofSteps])
    (by simp [Machines.Calls.ups, Machines.Calls.Ev.asUp, List.filterMap_cons, List.filterMap_nil,
          RfcFormIpReading.ipReading, hevA, evp, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
    (by simp [Machines.Calls.downs, Machines.Calls.Ev.asDown, List.filterMap_cons, List.filterMap_nil,
          hevA, evp, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
  have hat_ev : r.At (r.clock l now) [eva, evp] := by
    intro x hx t' ht'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · rw [Whole.io_time A.time_eq, Option.some.injEq] at ht'; omega
    · simp only [r, evp, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps, Option.some.injEq] at ht'; omega
  have hnowP : s'.host.now.val = r.latest (l ++ [eva, evp]) := by
    rw [show l ++ [eva, evp] = (l ++ [eva]) ++ [evp] by simp, latest_append, latest_append,
      latest_singleton_some _ _ _ (Whole.io_time A.time_eq), latest_singleton_some _ _ eff.val rfl, ← hnow_eq, hnow']
    omega
  have hstate := A.state_eq
  have hv6P : ReasmV6Entries (V6ZeroStored (protocolConfig6 (hostOf c e4 e6 g4 g6))) q'.reasm := by
    rw [hreasm', hstate]; exact hinv6
  have hagedP : q'.aged = s'.host.now.val := by rw [haged', A.aged_eq, hnow']
  have hrelP : IpRelAt mem H c e4 e6 g4 g6 ct (V6ZeroStored (protocolConfig6 (hostOf c e4 e6 g4 g6))) s' (l ++ [eva, evp])
      (h ++ [.above (.call (.pathTooBig t)), .up (.answer .taken)]) q' :=
    { runs := hrun'C, host := hrun'CH, inv := hinv', v6_entries := hv6P, kept := hkept', now_eq := hnowP, aged := hagedP }
  exact ⟨s', [eva, evp], by rw [hsame, hrunT], ⟨c, e6, hc, q', hrelP⟩, hat_ev,
    onTime_of_runs mem H c e4 e6 g4 g6 s s' l _ q q' hrun hinv (HostIs.now (by assumption)) hrun' hinv' _ hat_ev⟩

end IpLayerTop
