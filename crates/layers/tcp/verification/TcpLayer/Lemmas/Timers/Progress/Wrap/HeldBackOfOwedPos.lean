import FictionetLayerTcp
import StorageLaws
import TcpLayer.Inv.TopInv.OwesReply
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Deferred.UnblockedStep
import TcpLayer.Lemmas.Timers.Deferred.WalkRowColdMaskSound
import TcpLayer.Lemmas.Timers.Progress.Wrap.PrepareFullDeferredOwedResetStep
import TcpLayer.Effect.Tcp.Constants

/-! # A host with owed replies holds an output back

With a reply owed (`0 < owed_len`), `unblocked` clears every deferral and
`prepare` then answers the head of the owed queue: the host owes the layer
below an output that only the layer below's "later" holds back
(`HeldBack`). When the head reply was deferred at this time, `prepare`
itself answers `none` (the reply waits for the next time or `unblocked`),
so an arrival that finds the owed ring full may only rely on
`OwesPrepare ∨ HeldBack`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerScoreboard (ok_inj)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopTimersProgressWrap

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- With a reply owed, `unblocked` then `prepare` answers the owed head. -/
theorem held_back_of_owed_pos
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} (now : U64)
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hpos : 0 < s.owed_len.val) :
    HeldBack (tcpTakes mem) s now := by
  obtain ⟨s₁, hu, rel₁⟩ := TcpLayerTopTimersDeferred.unblocked_step hRel
  have hfields : s₁.owed_len = s.owed_len ∧ s₁.deferred_mask = 0#u8 := by
    rw [TcpLayerTopTimersDeferred.unblocked_spec] at hu
    split at hu
    · obtain ⟨_, _, hRows, _, _⟩ := hRel.witness
      obtain ⟨count, hcnt, _⟩ := hRows.count_ok
      obtain ⟨t', hc, -, -⟩ :=
        TcpLayerTopTimersDeferred.clear_deferred_spec mem laws.rows s (fun _ => ⟨count, hcnt⟩)
      rw [hc] at hu
      obtain rfl := ok_inj hu
      exact ⟨rfl, rfl⟩
    · rename_i hz
      obtain rfl := ok_inj hu
      refine ⟨rfl, ?_⟩
      by_contra hne
      exact hz (bne_iff_ne.mpr hne)
  have hpos₁ : 0 < s₁.owed_len.val := by rw [hfields.1]; exact hpos
  have hclear : (s₁.deferred_mask &&& DEFERRED_OWED) = 0#u8 := by
    rw [hfields.2]; apply UScalar.eq_of_val_eq; rw [UScalar.val_and]
    change (0 &&& DEFERRED_OWED.val) = 0; simp
  obtain ⟨_, _, _, -, -, -, -, -, -, -, -, hprep⟩ :=
    prepare_owed_reset_spec mem now rel₁ hpos₁ (Or.inl hclear)
  exact ⟨s₁, hu, _, _, hprep⟩

#print axioms held_back_of_owed_pos

/-- Whenever `0 < s.owed_len.val` in a `TcpTopRel` state and `Layer.prepare` is total at
`(s, now)`, the host owes an output (`OwesPrepare`) or holds one back that `unblocked`
releases (`HeldBack`, when the head reply was deferred at this time). -/
theorem owes_prepare_of_owed_pos_of_prepare_total
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} (now : U64)
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hpos : 0 < s.owed_len.val)
    (htotal : ∃ o s', (tcpTakes mem).LayerInst.prepare s now = ok (o, s')) :
    OwesReply mem s now := by
  obtain ⟨o, s', hprep⟩ := htotal
  cases o with
  | some hd => exact ⟨hpos, Or.inl ⟨hd, s', hprep⟩⟩
  | none => exact ⟨hpos, Or.inr (held_back_of_owed_pos mem now hRel hpos)⟩

#print axioms owes_prepare_of_owed_pos_of_prepare_total

end TcpLayerTopTimersProgressWrap
