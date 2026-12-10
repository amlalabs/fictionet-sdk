import TcpLayer.Lemmas.NoHangs.Prepare.Host.ChooseLen
import TcpLayer.Lemmas.NoHangs.Prepare.RowPreOfRel
import TcpLayer.Effect.Tcp.LayerPrepare

/-! # `prepare` does not raise `nhSilent`

`prepare_silent_le`: a `prepare` at `now` that answers a segment leaves
`nhSilent now` no higher. It runs at the time the measure reads
(`effAt now`: `step_clock`, `choose_len_facts`); deferral marks older than
that time it clears, and they were not counted; a row it ticks loses at
least 8 per timer reached and gains less (the cursor's move back is the due
timeout's part); a row's abort reset moved onto the owed ring lowers 4 to 3.
Native check: `layers/tcp/tests/suite/no_hangs.rs` (`prepare_raised`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopRowsInvPlus (TcpTopInvPlus)
open TcpLayerScoreboard (ok_inj bind_ok_inv)

set_option autoImplicit false
-- While `sorry` stands (work in progress): a `sorry` must not stop the modules after it.
set_option warningAsError false

namespace TcpLayerNoHangs

variable {cookieKey : Option TcpCookieKey}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

theorem prepare_silent_le {s s₁ : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} (now : U64)
    {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    (early : now.val < U64.max / 2)
    (rel : TcpTopInvPlus mem laws config key cookieKey s l h)
    (hprep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s₁)) :
    nhSilent mem now s₁ ≤ nhSilent mem now s := by
  have _ := early
  obtain ⟨cs, _, rows, _, _⟩ := rel.witness
  obtain ⟨n, hcnt, _⟩ := rows.1.count_ok
  change Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem s now =
    ok (some hd, s₁) at hprep
  simp only [TcpEffect.Tcp.layer_prepare_eq] at hprep
  obtain ⟨⟨o, s1⟩, hcl, hprep⟩ := bind_ok_inv hprep; simp only [uncurry_apply_pair] at hprep
  have le := choose_len_silent_le laws s s1 now n o hcnt rel.clock_inv.clock_lt_far
    (fun _ _ hi hr => rowPre_of_rel rel ⟨n, hcnt, hi, hr⟩) hcl
  cases o with
  | none => cases (Prod.mk.inj (ok_inj hprep)).1
  | some len =>
    cases hp : s1.prepared with
    | Nothing =>
      simp only [hp] at hprep
      cases (Prod.mk.inj (ok_inj hprep)).1
    | Reset =>
      simp only [hp] at hprep
      obtain ⟨_, _, hprep⟩ := bind_ok_inv hprep
      obtain ⟨_, _, hprep⟩ := bind_ok_inv hprep
      obtain ⟨_, _, hprep⟩ := bind_ok_inv hprep
      obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hprep)
      exact le
    | Row at_ =>
      simp only [hp] at hprep
      obtain ⟨o1, _, hprep⟩ := bind_ok_inv hprep
      cases o1 with
      | none => cases (Prod.mk.inj (ok_inj hprep)).1
      | some c =>
        simp only [lift, bind_ok] at hprep
        obtain ⟨⟨b_out, _, _⟩, _, hprep⟩ := bind_ok_inv hprep
        simp only [uncurry_apply_pair] at hprep
        obtain ⟨_, _, hprep⟩ := bind_ok_inv hprep
        obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hprep)
        exact le

#print axioms prepare_silent_le

end TcpLayerNoHangs
