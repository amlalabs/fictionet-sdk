import TcpLayer.Inv.TopInv.RowDefs.WindowWaits
import TcpLayer.Lemmas.AgreedSame.User.Common

/-! # What waits for the window under two readings of the log

The peer's SYN may fix what the connection agrees on. Two `Agreed` values that read the log the same see the same
waits in it, so the row keeps `WindowWaits`. -/

open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerTopAgreedSameBase (Same same_append_left)

set_option autoImplicit false

namespace TcpLayerTopInv

variable {Bf Rn : Type} {a a' : Agreed} {log : List (Entry Msg)}

private theorem reads (same : Same a a' (proj log)) :
    established a (proj log) = established a' (proj log) ∧ sndState a (proj log) = sndState a' (proj log) ∧
      queued a log = queued a' log ∧ zeroWindowRegime a (proj log) = zeroWindowRegime a' (proj log) :=
  ⟨TcpLayerTopDataAgreedIndep.established_agreed_indep a a' _,
    TcpLayerTopAgreedSameBase.sndState_agreed_same a a' _ same,
    TcpLayerTopAgreedSameUserCommon.queued_same a a' same,
    TcpLayerTopAgreedSameBase.zeroWindowRegime_agreed_same a a' same⟩

theorem Rested.agreed (same : Same a a' (proj log)) : Rested a log ↔ Rested a' log := by
  obtain ⟨stands, snd, -, -⟩ := reads same
  unfold Rested
  rw [stands, snd]

theorem RestedWith.agreed {shut : Bool} (same : Same a a' (proj log)) :
    RestedWith shut a log ↔ RestedWith shut a' log := by
  unfold RestedWith
  rw [Rested.agreed same, (reads same).2.2.2]

private theorem dataWaits (same : Same a a' (proj log)) : DataWaits a log ↔ DataWaits a' log := by
  obtain ⟨stands, snd, text, -⟩ := reads same
  unfold DataWaits
  rw [stands, snd, text]

theorem TextWaits.agreed (same : Same a a' (proj log)) : TextWaits a log ↔ TextWaits a' log := by
  unfold TextWaits
  rw [dataWaits same, (reads same).2.2.1, (reads same).2.2.2]

private theorem StoodFrom.agreed {P Q : List (Entry Msg) → Prop} {k : Nat} (stood : StoodFrom Q log k)
    (same : Same a a' (proj log)) (read : ∀ {part}, Same a a' (proj part) → (P part ↔ Q part)) : StoodFrom P log k :=
  ⟨stood.1, fun j low high => (read (by
    rw [← List.take_append_drop j log, SendStream.proj_append] at same
    exact same_append_left same)).mpr (stood.2 j low high)⟩

theorem WindowWaits.agreed {row : conn.Conn Bf Rn} (kept : WindowWaits row a log) (same : Same a a' (proj log)) :
    WindowWaits row a' log where
  since live shut k e stood := kept.since live shut k e (stood.agreed same RestedWith.agreed)
  counted live rested := kept.counted live ((Rested.agreed same).mpr rested)
  closed waits := kept.closed ⟨(dataWaits same).mpr waits.1, (reads same).2.2.2.trans waits.2⟩
  text k x m stood := kept.text k x m (stood.agreed same TextWaits.agreed)
  retried live rested := kept.retried live ((Rested.agreed same).mpr rested)
  put_off live waits := kept.put_off live ((TextWaits.agreed same).mpr waits)
  timed live rested none_ := (kept.timed live ((RestedWith.agreed same).mpr rested) none_).of_frame
    (· ∘ (TextWaits.agreed same).mpr) id

end TcpLayerTopInv
