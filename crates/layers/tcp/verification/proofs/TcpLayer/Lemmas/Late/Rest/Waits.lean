import TcpLayer.Lemmas.Late.Rest.Kept
import TcpLayer.Lemmas.Late.Window.Open
import TcpLayer.Lemmas.Timers.OfferRow.HeldTextKept

/-! # Text that rests in a row waits in the log -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerLate

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {own : Nat → List (Inc Msg)}

/-- The text of a row that rests waits in the log. -/
theorem rests_waits (rows : RowsInv mem laws config key cookieKey deviceMtu s own l) {i : Usize} {row : conn.Conn Bf Rn}
    (slot : SlotSome mem s i row) (rests : TextRests row) :
    ∃ inc, ActiveRowInc deviceMtu mem laws s own l i row inc ∧ HasFourTuple row.state ∧ row.state ≠ .TimeWait ∧
      TextWaits inc.agreed (entries inc.log) := by
  have open_ : HasFourTuple row.state ∧ row.state ≠ .SynSent ∧ row.state ≠ .SynReceived ∧ row.state ≠ .TimeWait := by
    rcases rests.opened with is | is | is | is | is | is <;> simp [conn.Conn.state, is, HasFourTuple]
  obtain ⟨four, notSyn, notReceived, live⟩ := open_
  have wf := (rows.slot_wf i row slot).connected four
  obtain ⟨inc, last, matched, -⟩ := wf.matched
  have active : ActiveRowInc deviceMtu mem laws s own l i row inc :=
    ⟨slot, fun closed => by rw [closed] at four; exact four, last, matched⟩
  have stands := TcpLayerTopTimersOfferRow.established_of_open four matched rests.acked
    (congrArg UScalar.val rests.una).le notSyn notReceived live
  obtain ⟨-, una, next, -⟩ := matched.snd_sync four (rests.una ▸ rests.acked)
  have idle := una.trans ((congrArg (UInt32.ofNat ·.val) rests.una).trans next.symm)
  have queued := (TcpLayerNothingLeft.row_acked matched four wf ((Bool.and_eq_true _ _).mp stands).2 idle).2.2
  have text := rests.text.trans_eq queued.symm
  exact ⟨inc, active, four, live, ⟨stands, idle, .inl text⟩, text,
    (regime matched four wf live rests.acked).trans (decide_eq_false rests.window)⟩

end TcpLayerLate
