import TcpLayer.Lemmas.NoHangs.Measure
import TcpLayer.Effect.Tcp.TakeOwed
import TcpLayer.Effect.Tcp.ChosenOwed

/-! # A refused reset lowers `nhSilent`

`unsent_reset_silent_lt`: `unsent` on a chosen reset (`Tcp::unsent_chosen`,
`crates/layers/tcp/src/lib.rs`) takes it off the owed ring (`take_owed`): `owed_len`
falls by one, and the rows, the time the moves run at, the deferral marks and the
number of replies passed over stay. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopTimersBurst
open TcpLayerTopRowsInvPlus (TcpTopInvPlus)
open TcpLayerStepClock (effNow effNow_val stepped stepped_clock step_clock_eq)
open TcpLayerScoreboard (ok_inj bind_ok_inv sub_ok)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerNoHangs

variable {M Bf Rn Rw Ow : Type}

variable (mem : memory.Memory M Bf Rn Rw Ow)

/-- What `unsent_chosen` does on a chosen reset. -/
theorem unsent_chosen_reset_fields (s s' : Tcp M Bf Rn Rw Ow) (now : U64)
    (hp : s.prepared = Prepared.Reset) (h : Tcp.unsent_chosen mem s now = ok s') :
    s'.rows = s.rows ∧ s'.clock = effNow s now ∧ s'.owed_len.val + 1 = s.owed_len.val ∧
    TcpEffect.chosenOwed s' = TcpEffect.chosenOwed s ∧ s'.deferred_at = s.deferred_at := by
  rw [TcpEffect.Tcp.unsent_chosen_eq, step_clock_eq, bind_ok, TcpLayerStepClock.stepped_eq] at h
  simp only [uncurry_apply_pair, hp] at h
  obtain ⟨⟨_, _⟩, take, h⟩ := bind_ok_inv h
  obtain rfl := ok_inj h
  obtain ⟨_, _, _, fewer, rfl⟩ := TcpEffect.Tcp.take_owed_shape take
  refine ⟨rfl, rfl, ?_, rfl, rfl⟩
  obtain ⟨some, less⟩ := sub_ok _ _ _ fewer
  simp only [UScalar.ofNatCore_val_eq] at some less
  dsimp only
  omega

variable {mem}

theorem unsent_reset_silent_lt {s₁ s' : Tcp M Bf Rn Rw Ow} (now : U64)
    (hp : s₁.prepared = Prepared.Reset)
    (hmove : Tcp.unsent_chosen mem s₁ now = ok s') :
    nhSilent mem now s' < nhSilent mem now s₁ := by
  obtain ⟨hrows, hclk, howed, hchosen, hat⟩ := unsent_chosen_reset_fields mem s₁ s' now hp hmove
  have he : effAt now s' = effAt now s₁ := by
    rw [effAt_eq, effAt_eq, effNow_val, effNow_val, hclk, effNow_val]
    omega
  unfold nhSilent replyPart
  rw [hrows, he, show marksAt (effAt now s₁) s' = marksAt (effAt now s₁) s₁ by unfold marksAt; rw [hat],
    hat, hchosen]
  omega

end TcpLayerNoHangs
