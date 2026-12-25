import IpLayer.Lemmas.SpecFields.WholeAnyIds4
import IpLayer.Step.Driven.Expire
import IpLayer.Top.Rfc.ArrivalPre
import IpLayer.Top.Rfc.IpRelClose
import IpLayer.Lemmas.SpecFields.HostStep

/-! # Expiry keeps the host relation

The invariant transition supplies the quiet expiry events. The relation wrapper
carries the call history and clock bookkeeping through those same events. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerHost IpLayerExpire IpLayerTop IpLayerV6
open Machines (callNow)
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerDriven

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- Expiry at a nondecreasing time preserves the host relation and call history. -/
theorem ip_expire_keeps
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (H : Whole.Hosts)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128) {ct : Whole.State → Prop}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {l : List Whole.Ev} {h : List IpEv} (now : U64)
    (hrel : IpRelCore mem H c e4 e6 g4 g6 ct s l h)
    (hle : s.host.now.val ≤ now.val) :
    ∃ s' es, Ip.expire mem s now = ok s' ∧
      IpRelCore mem H c e4 e6 g4 g6 ct s' (l ++ es) h ∧
      (Whole.wholeAnyIds4 H ipChoices).clock (l ++ es) now =
        (Whole.wholeAnyIds4 H ipChoices).clock l now ∧
      (Whole.wholeAnyIds4 H ipChoices).At
        ((Whole.wholeAnyIds4 H ipChoices).clock l now) es ∧
      Machines.Calls.OnTime (Whole.wholeAnyIds4 H ipChoices) l es
        ((Whole.wholeAnyIds4 H ipChoices).clock l now)
        ((Whole.wholeAnyIds4 H ipChoices).clock l now) ∧
      ∀ e ∈ es, QuietAt c e4 e6 g4 g6 e ((Whole.wholeAnyIds4 H ipChoices).clock l now) := by
  obtain ⟨q, hrq⟩ := hrel
  have hrunC := hrq.runs
  have hrun := hrq.runsInit
  have hinv := hrq.inv
  have hinv6 := hrq.v6_entries
  have hkept := hrq.kept
  have hnow := hrq.now_eq
  obtain ⟨s1, q1, es, run, P, ht⟩ :=
    ip_expire_keeps_inv mem c e4 e6 g4 g6 now hrun hinv hinv6 hle
  let eff := callNow now
  obtain ⟨hrun1C, hH1⟩ := runs_append_steps hrunC hrq.host P.runs
    (fun e he => Whole.not_reconfig_of_below_nil (H := H) (ch := ipChoices) (P.io e he).below (P.io e he).above)
    (fun e he => Whole.not_setsHost_of_above_nil (H := H) (ch := ipChoices) (P.io e he).above)
    (fun e he => Whole.keepsOwed4_of_silent (H := H) (ch := ipChoices) (P.io e he).below (P.io e he).above (P.io e he).down)
    (owedAtomic_of_ok P.inv.owedOk)
  have hrun1 := hrun1C.runs
  have hnow1 : (es = [] ∧ s1.host.now.val = s.host.now.val) ∨ (es ≠ [] ∧ s1.host.now.val = eff.val) := by
    by_cases hes : es = []
    · exact Or.inl ⟨hes, by rw [P.none_expired hes]⟩
    · exact Or.inr ⟨hes, P.now_eq hes⟩
  have hF := pre_facts mem H c e4 e6 g4 g6 now eff.val hrun hinv hkept hnow ht hrun1 hH1 P.inv
    (fun e he => ⟨(P.io e he).below, (P.io e he).above, (P.io e he).up, (P.io e he).down,
      (P.io e he).time⟩) hnow1
  have hclk : (Whole.wholeAnyIds4 H ipChoices).clock l now = eff.val := by
    unfold Machines.Rfc.clock Machines.callTime
    rw [← hnow]
    change _ = (callNow now).val
    rw [ht]
  have pre : IpRelPre mem H c e4 e6 g4 g6 ct (V6ZeroStored (protocolConfig6 (hostOf c e4 e6 g4 g6))) s1 (l ++ es) h q1 :=
    { runs := hrun1C, host := hH1, inv := P.inv, v6_entries := P.inv6, kept := hF.kept, now_eq := hF.now_eq }
  have haged := IpLayerRuns.runs_aged_at P.runs (fun e he => Or.inr (P.io e he).time)
  have hmove : q1.aged = s1.host.now.val ∨ s1.host.now.val = eff.val :=
    close_move hrq.aged (by rw [ht]; exact Nat.le_max_right _ _) P.inv.agedLe haged
      (hnow1.imp And.right And.right)
  obtain ⟨es', qa, closed, atTime, onTime, _, quiet⟩ :=
    IpRelPre.close_with_quiet hrun (fun k r hm _ => hinv.sound k r hm) pre (hclk ▸ hF.at_clock) hmove
  have latest : (Whole.wholeAnyIds4 H ipChoices).latest (l ++ es') =
      (Whole.wholeAnyIds4 H ipChoices).latest (l ++ es) :=
    closed.now_eq.symm.trans hF.now_eq
  have clockEq : (Whole.wholeAnyIds4 H ipChoices).clock (l ++ es') now =
      (Whole.wholeAnyIds4 H ipChoices).clock l now := by
    have old := hF.clock_eq
    unfold Machines.Rfc.clock at old ⊢
    rw [latest]
    exact old
  refine ⟨s1, es', run, ⟨qa, closed⟩, clockEq, ?_, ?_, ?_⟩
  · rw [hclk]; exact atTime
  · rw [hclk]; exact onTime
  · intro e he
    rw [hclk]
    rcases quiet e he with old | added
    · exact P.io e old
    · exact ⟨added.1, added.2.1, added.2.2.1, added.2.2.2.1, added.2.2.2.2⟩

end IpLayerDriven
