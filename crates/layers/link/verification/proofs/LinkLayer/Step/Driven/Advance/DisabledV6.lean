import LinkLayer.Step.DisabledV6Eth

/-! # Clock advancement on Ethernet with IPv6 disabled (`DisabledV6EthRel`): `Link::advance`

As for `TopRel`: the call keeps the relation with the log grown by the
time passing (`Ev.tick` and the ARP flushes it makes due, at the call's
clock), nothing crossed. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp LinkLayerTop LinkLayerDisabledV6Eth

set_option autoImplicit false

namespace LinkDriven

variable {lm : _root_.Link.Calls.LinkMemory}

/-- **`DisabledV6EthRel`.** -/
theorem advance_keeps_disabled_v6 {c : _root_.Link.Calls.Config} {s : lm.State}
    {l : List _root_.Link.Calls.Ev}
    {h : List (Machines.Calls.Ev (fictionet_interface_frames.Wire (Slice U8))
      (fictionet_interface_packets.ToIp (Slice U8))
      (fictionet_interface_packets.Frame U32)
      fictionet_interface_packets.Taken
      fictionet_interface_frames.Device
      fictionet_interface_frames.Device
      fictionet_interface_packets.LinkCall
      fictionet_interface_packets.LinkAnswer
      fictionet_interface_datagrams.SendRefusal)}
    (now : U64) (hrel : DisabledV6EthRel c s l h) :
    ∃ es, DisabledV6EthRel c (LinkEffect.advancedLink s now) (l ++ es) h ∧
      (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l now) es ∧
      Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es
        ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now) := by
  obtain ⟨q, hrun, hkept, inv⟩ := hrel
  obtain ⟨es_t, q1, -, hnow1_val, -, -, hrun_t, hsil_t, -, -, -, inv1, -⟩ :=
    disabled_tick inv now
  have hclk_eq := disabled_clock_eq_max hrun inv now
  have hrun1 := runs_append hrun hrun_t
  have ht_b : es_t.flatMap (_root_.Link.Calls.rfc c).below = [] :=
    List.flatMap_eq_nil_iff.mpr fun e he => (hsil_t e he).1
  have ht_a : es_t.flatMap (_root_.Link.Calls.rfc c).above = [] :=
    List.flatMap_eq_nil_iff.mpr fun e he => (hsil_t e he).2.1
  have ht_u : es_t.flatMap (_root_.Link.Calls.rfc c).up = [] :=
    List.flatMap_eq_nil_iff.mpr fun e he => (hsil_t e he).2.2.1
  have ht_d : es_t.flatMap (_root_.Link.Calls.rfc c).down = [] :=
    List.flatMap_eq_nil_iff.mpr fun e he => (hsil_t e he).2.2.2.1
  have hkept1 : Machines.Calls.Kept (_root_.Link.Calls.rfc c) _root_.Link.Calls.linkReading
      (l ++ es_t) h := by
    have hkept' := hkept
    rw [← linkReading_eq_core] at hkept' ⊢
    simpa using kept_extend hrun hrun_t hkept' (xs := [])
      (by rw [ht_b]; rfl) (by rw [ht_a]; rfl) (by rw [ht_u]; exact List.Forall₂.nil)
      (by rw [ht_d]; exact List.Forall₂.nil)
  have hat1 : (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l now) es_t :=
    fun e he t' ht' => by
      rw [hclk_eq, ← hnow1_val]
      rcases (hsil_t e he).2.2.2.2 with hnone | hsome
      · rw [hnone] at ht'; cases ht'
      · rw [hsome] at ht'; exact Option.some.inj ht'.symm
  exact ⟨es_t, ⟨q1, hrun1, hkept1, inv1⟩, hat1, disabled_onTime hrun1 inv1 _ _⟩

end LinkDriven
