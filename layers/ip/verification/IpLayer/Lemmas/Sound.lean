import IpLayer.Lemmas.Reassemble.PlaceWriteStep
import IpLayer.Lemmas.Runs
import IpLayer.Lemmas.SpecFields.ReasmSlots

/-! # A gathering slot that matches its entry is `Sound`

`IpLayerRuns.Sound r` says no untimed drop (`dropReasm4`, `dropReasm6`) applies to the unfinished reassembly
`r`. A gathering slot has an ECN code (the slot's ECN bits never hold both Not-ECT and CE), and every fragment
ends at or before the total once the total is known: the slot's reach is the largest finish, and it is at most
the total. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host
set_option autoImplicit false

namespace IpLayerSound

theorem le_foldr_max (frags : List Fragment) (g : Fragment) (hg : g ∈ frags) :
    g.finish ≤ (frags.map Fragment.finish).foldr max 0 := by
  induction frags with
  | nil => simp at hg
  | cons f fs ih =>
    simp only [List.map_cons, List.foldr_cons]
    rcases List.mem_cons.mp hg with rfl | hm
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih hm) (Nat.le_max_right _ _)

/-- A gathering slot that matches the entry `q` has an ECN code for the fragments of `q`. -/
theorem ecn_code_of_slot {cfg : HostConfig} {life : FictionetSpec.Ip.Host.Key → Nat} {dataMax : Nat} {bs : Slice U8} {i : Nat}
    {sl : reasm.Slot} {k : Key} {q : Reassembly}
    (hm : SlotMatches (life := life) cfg dataMax bs i sl k q) (hg : sl.phase = .Gathering) :
    ∃ code, ReassemblyEcn q.fragments code := by
  have hG := hm.gathering hg
  have hecn_fold := hG.ecn_eq
  have hecn_nmix := hG.ecn_no_mix
  refine reassemblyEcn_available q.fragments (fun f hf => (hG.fragment_ok hf).ecn_lt) ?_
  rintro ⟨h0, h3⟩
  have hn := (mark_ecn_bit_iff sl.ecn.val).mp hecn_nmix
  apply hn
  rw [hecn_fold, testBit_fold, testBit_fold]
  simp only [Nat.zero_testBit, Bool.false_or, decide_eq_true_eq]
  exact ⟨h0, h3⟩

/-- A gathering slot that matches the entry `q` makes `q` sound. -/
theorem sound_of_slot {cfg : HostConfig} {life : FictionetSpec.Ip.Host.Key → Nat} {dataMax : Nat} {bs : Slice U8} {i : Nat}
    {sl : reasm.Slot} {k : Key} {q : Reassembly}
    (hm : SlotMatches (life := life) cfg dataMax bs i sl k q) (hg : sl.phase = .Gathering)
    (hwf : SlotWf dataMax bs i sl) : IpLayerRuns.Sound q := by
  have hecn := ecn_code_of_slot hm hg
  have hG := hm.gathering hg
  have htot := hG.total_last
  have hreach := hG.reach_eq
  have hlast : ∀ g ∈ q.fragments, ∀ n, q.last = some n → g.finish ≤ n := by
    intro g hgm n hn
    have hge : g.finish ≤ q.reach := le_foldr_max q.fragments g hgm
    have hn_tot : sl.total ≠ reasm.UNKNOWN ∧ n = sl.total.val := by
      rcases htot with ⟨_, hl⟩ | ⟨hne, hl⟩
      · rw [hl] at hn; cases hn
      · rw [hl] at hn; exact ⟨hne, (Option.some.inj hn).symm⟩
    have hph : sl.phase ≠ .Free := by rw [hg]; intro hc; cases hc
    rcases hwf.totalBound hph with hu | ⟨hle, _⟩
    · exact absurd hu hn_tot.1
    · rw [hn_tot.2]; unfold Reassembly.reach at hge hreach; omega
  refine ⟨hecn, hlast, ?_⟩
  intro f hf hmore g hgm
  exact hlast g hgm f.finish ((hG.fragment_ok hf).last_eq hmore)

end IpLayerSound
