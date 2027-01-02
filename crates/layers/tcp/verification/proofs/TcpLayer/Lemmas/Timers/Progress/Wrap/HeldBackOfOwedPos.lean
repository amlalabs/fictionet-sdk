import FictionetLayerTcp
import StorageLaws
import TcpLayer.Inv.TopInv.OwesReply
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Deferred.UnblockedStep
import TcpLayer.Lemmas.Timers.Deferred.WalkRowColdMaskSound
import TcpLayer.Lemmas.Queue.ChosenEntry
import TcpLayer.Lemmas.Timers.Deferred.Settled
import TcpLayer.Lemmas.Timers.Progress.Wrap.PrepareOfRowOffersWhenEmpty
import TcpLayer.Effect.Tcp.ChooseOwing
import TcpLayer.Lemmas.Timers.ColdWalk.Run
import TcpLayer.Effect.Tcp.Constants

/-! # A host with owed replies holds an output back

With a reply owed (`0 < owed_len`), `unblocked` clears every deferral, and
`prepare` then answers a segment of a row or the first reply: the host owes the
layer below an output that only the layer below's "later" holds back
(`HeldBack`). When every reply was deferred at this time, `prepare` itself may
answer `none` (they wait for the next time or `unblocked`), so an arrival that
finds the owed ring full may only rely on `OwesPrepare ∨ HeldBack`. -/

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

/-- With a reply owed, `unblocked` then `prepare` answers an output. -/
theorem held_back_of_owed_pos
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} (now : U64)
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hpos : 0 < s.owed_len.val)
    (total : ∀ s₁, (tcpTakes mem).LayerInst.unblocked s = ok s₁ →
      ∃ o s', (tcpTakes mem).LayerInst.prepare s₁ now = ok (o, s')) :
    HeldBack (tcpTakes mem) s now := by
  obtain ⟨s₁, hu, rel₁⟩ := TcpLayerTopTimersDeferred.unblocked_step hRel
  obtain ⟨owing, idle⟩ : 0 < s₁.owed_len.val ∧ s₁.deferred_mask = 0#u8 := by
    rw [TcpLayerTopTimersDeferred.unblocked_spec] at hu
    split at hu
    · obtain ⟨_, _, hRows, _, _⟩ := hRel.witness
      obtain ⟨count, hcnt, _⟩ := hRows.count_ok
      obtain ⟨t', hc, -, -⟩ :=
        TcpLayerTopTimersDeferred.clear_deferred_spec mem laws.rows s (fun _ => ⟨count, hcnt⟩)
      rw [hc] at hu
      obtain rfl := ok_inj hu
      exact ⟨hpos, rfl⟩
    · rename_i hz
      obtain rfl := ok_inj hu
      exact ⟨hpos, Classical.not_not.mp fun set_ => hz (bne_iff_ne.mpr set_)⟩
  obtain ⟨_, _, rows, _, _⟩ := rel₁.witness
  obtain ⟨count, counted, _⟩ := rows.count_ok
  obtain ⟨s₂, -, shape, native⟩ :=
    TcpLayerTopTimersDeferred.choose_len_owing laws.rows now owing counted
  obtain ⟨owing₂, idle₂⟩ : 0 < s₂.owed_len.val ∧ s₂.deferred_mask = 0#u8 := by
    rcases shape with ⟨rfl, -⟩ | ⟨-, _, rfl⟩
    · exact ⟨owing, idle⟩
    · exact ⟨owing, rfl⟩
  obtain ⟨_, after, run⟩ := total s₁ hu
  obtain ⟨answer, chosen⟩ : ∃ answer, Tcp.choose_len mem s₁ now = ok (answer, after) := by
    cases (TcpEffect.Tcp.prepare_effect mem s₁ now _ _).mp run <;> exact ⟨_, by assumption⟩
  cases answer with
  | some len =>
    obtain ⟨_, run, -⟩ := prepare_some_of_choose_len mem now _ rel₁ chosen
    exact ⟨s₁, hu, _, _, run⟩
  | none =>
    cases TcpEffect.Tcp.chooseOwing_run (native.symm.trans chosen) with
    | after asked walk again =>
      have frame := TcpLayerColdWalk.frame_of_run walk
      cases again with
      | wait _ all =>
        refine absurd ?_ all
        rw [TcpEffect.chosenOwed_first (by dsimp only; rw [frame.mask]; cases asked <;>
          (dsimp only; rw [idle₂]; exact UScalar.eq_of_val_eq (by rw [UScalar.val_and]; simp)))]
        exact Nat.lt_of_lt_of_le (by cases asked <;> exact owing₂) frame.owed_ge

#print axioms held_back_of_owed_pos

/-- With a reply owed and `prepare` total, the host owes an output (`OwesPrepare`) or holds one
back that `unblocked` releases (`HeldBack`, when every reply was deferred at this time). -/
theorem owes_reply_of_owed_pos
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} (now : U64)
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hpos : 0 < s.owed_len.val)
    (here : ∃ o s', (tcpTakes mem).LayerInst.prepare s now = ok (o, s'))
    (released : ∀ s₁, (tcpTakes mem).LayerInst.unblocked s = ok s₁ →
      ∃ o s', (tcpTakes mem).LayerInst.prepare s₁ now = ok (o, s')) :
    OwesReply mem s now := by
  obtain ⟨o, s', run⟩ := here
  cases o with
  | some hd => exact ⟨hpos, .inl ⟨hd, s', run⟩⟩
  | none => exact ⟨hpos, .inr (held_back_of_owed_pos mem now hRel hpos released)⟩

#print axioms owes_reply_of_owed_pos

/-- `owes_reply_of_owed_pos` where `prepare` answers for every host with these logs. -/
theorem owes_reply_of_rel
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} (now : U64)
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h) (hpos : 0 < s.owed_len.val)
    (total : ∀ {t}, TcpTopRel mem laws config key cookieKey deviceMtu t l h →
      ∃ o t', (tcpTakes mem).LayerInst.prepare t now = ok (o, t')) :
    OwesReply mem s now :=
  owes_reply_of_owed_pos mem now hRel hpos (total hRel) fun _ run => by
    obtain ⟨_, same, kept⟩ := TcpLayerTopTimersDeferred.unblocked_step hRel
    exact total (ok_inj (same.symm.trans run) ▸ kept)

end TcpLayerTopTimersProgressWrap
