import IpLayer.Step.Driven.Expire
import IpLayer.Top.Rfc.ArrivalPre
import IpLayer.Top.Rfc.IpRelCore

/-! # Expiry keeps the host relation

The invariant transition supplies the quiet expiry events. The relation wrapper
carries the call history and clock bookkeeping through those same events. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerHost IpLayerExpire IpLayerTop
open Machines (callNow)
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerDriven

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- Expiry at a nondecreasing time preserves the host relation and call history. -/
theorem ip_expire_keeps
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {l : List Whole.Ev} {h : List IpEv} (now : U64)
    (hrel : IpRelCore mem c e4 e6 g4 g6 s l h)
    (hle : s.host.now.val ≤ now.val) :
    ∃ s' es, Ip.expire mem s now = ok s' ∧
      IpRelCore mem c e4 e6 g4 g6 s' (l ++ es) h ∧
      (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).clock (l ++ es) now =
        (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).clock l now ∧
      (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).At
        ((Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).clock l now) es ∧
      Machines.Calls.OnTime (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices) l es
        ((Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).clock l now)
        ((Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).clock l now) ∧
      ∀ e ∈ es, QuietAt c e4 e6 g4 g6 e ((Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).clock l now) := by
  obtain ⟨q, hrq⟩ := hrel
  have hrun := hrq.runs
  have hinv := hrq.inv
  have hinv6 := hrq.v6_entries
  have hkept := hrq.kept
  have hnow := hrq.now_eq
  obtain ⟨s1, q1, es, run, P, ht⟩ :=
    ip_expire_keeps_inv mem c e4 e6 g4 g6 now hrun hinv hinv6 hle
  let eff := callNow now
  have hrun1 : Machines.Rfc.Runs Whole.State.Initial (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices)
      (l ++ es) q1 := runs_append_list hrun P.runs
  have hnow1 : (es = [] ∧ s1.host.now.val = s.host.now.val) ∨ (es ≠ [] ∧ s1.host.now.val = eff.val) := by
    by_cases hes : es = []
    · exact Or.inl ⟨hes, by rw [P.none_expired hes]⟩
    · exact Or.inr ⟨hes, P.now_eq hes⟩
  have hF := pre_facts mem c e4 e6 g4 g6 now eff.val hrun hinv hkept hnow ht hrun1 P.inv
    (fun e he => ⟨(P.io e he).below, (P.io e he).above, (P.io e he).up, (P.io e he).down,
      (P.io e he).time⟩) hnow1
  have hclk : (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).clock l now = eff.val := by
    unfold Machines.Rfc.clock Machines.callTime
    rw [← hnow]
    change _ = (callNow now).val
    rw [ht]
  refine ⟨s1, es, run,
    ⟨q1, { runs := hrun1, inv := P.inv, v6_entries := P.inv6, kept := hF.kept, now_eq := hF.now_eq }⟩,
    hF.clock_eq, hF.at_clock, hF.on_time, ?_⟩
  intro e he
  rw [hclk]
  exact P.io e he

end IpLayerDriven
