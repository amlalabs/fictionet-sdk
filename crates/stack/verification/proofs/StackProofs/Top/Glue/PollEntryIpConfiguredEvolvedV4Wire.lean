import StackProofs.Top.Glue.PollNativeIpAdmissionStack
import StackProofs.Top.Glue.PollEntryIpConfigNative
import IpLayer.Lemmas.V4.Refused
import IpLayer.Top.Routes.HeldAddress4
import IpLayer.Top.Admission.Class4
import IpLayer.Top.Routes.Select4
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedHelpers
import StackProofs.Top.Glue.PollEntryIpConfiguredReasmWire
import IpLayer.Top.Error4.Send

/-! The IPv4 host after its clock went on, on `IpEvolvedInv`. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerReassemble IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

abbrev IpHostEV4 (R MB : Usize) :=
  Host (IpArena R MB) (Array Cidr4 4#usize) (Array Cidr6 4#usize)
    (Array routes.Route4 8#usize) (Array routes.Route6 8#usize)
    (Array reasm.Slot 4#usize) (Array U8 R) (Array icmp.Message 4#usize) (Array U8 MB)
    (Array PathMtu4 61#usize) (Array Pmtu6 61#usize)

variable {R MB : Usize}

section V4SendEvolved

variable {R MB : Usize}

/-- `Host.tick` followed by `if routes4_len != 0 then Host.set_now else ok` on
`IpEvolvedInv` (monotonic for arbitrary `now : U64`). -/
theorem tick_and_set_now4_evolved
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpEvolvedInv c e4 e6 r4 r6 g4 g6 s q) (now : U64) :
    ∃ eff h',
      (do
        let (now1, h1) ← Host.tick (StackEffect.Tx.ipMem R MB) s.host now
        if h1.routes4_len != 0#usize then Host.set_now (StackEffect.Tx.ipMem R MB) h1 now1
        else ok h1) = ok h' ∧
      h'.now = eff ∧ eff.val = max (min now.val (U64.max - 1)) s.host.now.val ∧
      eff.val < U64.max ∧ s.host.now.val ≤ eff.val ∧
      h'.limit = s.host.limit ∧ h'.config = s.host.config ∧
      IpEvolvedInv c e4 e6 r4 r6 g4 g6 { s with host := h' } q := by
  obtain ⟨eff, h1, htick⟩ := host_tick_val (StackEffect.Tx.ipMem R MB) s.host now
  have hh1 := htick.host_eq; subst hh1
  have heff_val : eff.val = max (min now.val (U64.max - 1)) s.host.now.val := by
    rw [htick.eff_val]; exact Nat.max_comm _ _
  have heff_ge : s.host.now.val ≤ eff.val := by rw [heff_val]; exact Nat.le_max_right _ _
  have heff_lt : eff.val < U64.max := by have := hinv.nowBelowMax; omega
  have hinv1 := hinv.with_now heff_ge heff_lt
  by_cases hr4 : s.host.routes4_len = 0#usize
  · refine ⟨eff, { s.host with now := eff }, ?_, rfl, heff_val, heff_lt, heff_ge, rfl, rfl, hinv1⟩
    rw [htick.run, bind_ok]; change (if s.host.routes4_len != 0#usize then _ else _) = _; simp [hr4]
  · have hct_eff : callNow eff = eff := by
      apply UScalar.eq_of_val_eq; rw [callNow_val]; omega
    obtain ⟨h2, hset, hnow2, hlim2, _, hinv2⟩ := hinv1.with_set_now eff (by rw [hct_eff])
    refine ⟨eff, h2, ?_, hnow2.trans hct_eff, heff_val, heff_lt, heff_ge, hlim2,
      by rw [hinv2.cfgEq, hinv.cfgEq], hinv2⟩
    rw [htick.run, bind_ok]; change (if s.host.routes4_len != 0#usize then _ else _) = _
    have hne : (s.host.routes4_len != 0#usize) = true := by simpa using hr4
    simp only [hne, ↓reduceIte]; exact hset

end V4SendEvolved

#print axioms tick_and_set_now4_evolved

end StackGlue.Poll
