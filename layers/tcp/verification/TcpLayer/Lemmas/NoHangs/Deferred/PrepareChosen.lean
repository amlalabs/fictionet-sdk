import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Tcp.LayerPrepare

/-! # The state `prepare` answers a segment in is the one `choose_len` left

`prepare_choose_len`: when `prepare` answers a header, it reads the segment
`choose_len` chose (the owed head or a row's) and changes nothing more: its
state is the one `choose_len` answered `some len` in. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv
open TcpLayerScoreboard (ok_inj bind_ok_inv)

set_option autoImplicit false

namespace TcpLayerNoHangs

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

theorem prepare_choose_len {s s₁ : Tcp M Bf Rn Rw Ow} {now : U64}
    {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    (hprep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s₁)) :
    ∃ len, Tcp.choose_len mem s now = ok (some len, s₁) := by
  change Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem s now =
    ok (some hd, s₁) at hprep
  simp only [TcpEffect.Tcp.layer_prepare_eq] at hprep
  obtain ⟨⟨o, s1⟩, hcl, hprep⟩ := bind_ok_inv hprep
  simp only [uncurry_apply_pair] at hprep
  cases o with
  | none => cases (Prod.mk.inj (ok_inj hprep)).1
  | some len =>
    refine ⟨len, ?_⟩
    rw [hcl]
    cases hp : s1.prepared with
    | Nothing => simp only [hp] at hprep; cases (Prod.mk.inj (ok_inj hprep)).1
    | Reset =>
      simp only [hp] at hprep
      obtain ⟨_, _, hprep⟩ := bind_ok_inv hprep
      obtain ⟨_, _, hprep⟩ := bind_ok_inv hprep
      obtain ⟨_, _, hprep⟩ := bind_ok_inv hprep
      obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hprep)
      rfl
    | Row ridx =>
      simp only [hp] at hprep
      obtain ⟨o_row, _, hprep⟩ := bind_ok_inv hprep
      cases o_row with
      | none => cases (Prod.mk.inj (ok_inj hprep)).1
      | some row0 =>
        simp only [lift, bind_ok] at hprep
        obtain ⟨⟨b_out, _, _⟩, hbo, hprep⟩ := bind_ok_inv hprep
        simp only [uncurry_apply_pair] at hprep
        have hb_eq : b_out = s1.built := by
          split at hbo
          · obtain ⟨_, _, hbo⟩ := bind_ok_inv hbo; exact (Prod.mk.inj (ok_inj hbo)).1.symm
          · exact (Prod.mk.inj (ok_inj hbo)).1.symm
        obtain ⟨_, _, hprep⟩ := bind_ok_inv hprep
        obtain ⟨_, hs_eq⟩ := Prod.mk.inj (ok_inj hprep)
        have e : s₁ = s1 := by rw [← hs_eq, ← hp, hb_eq]
        rw [e]

end TcpLayerNoHangs
