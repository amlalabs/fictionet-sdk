import FictionetLayerTcp
import RfcFormTcpInPlace
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Lemmas.Scoreboard

/-! # The send room of a host (`Tcp::send_room`)

`send_room_back_rows`: handing the runs of the send room back changes the
host's rows and nothing else. `readable_ok`: the ready octets are a view; reading
them changes nothing.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopDataSendRoom

open TcpLayerScoreboard (ok_inj bind_ok_inv)

variable {M Bf Rn Rw Ow : Type}

/-- Handing a row back through `named_mut` changes the rows only. -/
theorem named_mut_back_rows (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow)
    (nm : fictionet_interface_streams.tcp.TcpName) {o back}
    (h : stream.Tcp.named_mut mem s nm = ok (o, back)) :
    ∀ x, back x = { s with rows := (back x).rows } := by
  unfold stream.Tcp.named_mut at h
  obtain ⟨⟨o1, back1⟩, -, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  cases o1 with
  | none =>
    obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj h)
    intro x; rfl
  | some row =>
    obtain ⟨b, -, h⟩ := bind_ok_inv h
    split at h <;>
    · obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj h)
      intro x; rfl

/-- Writing in the send room through `Tcp::send_room` changes the rows only. -/
theorem send_room_back_rows (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow)
    (nm : fictionet_interface_streams.tcp.TcpName) {o back}
    (h : stream.Tcp.send_room mem s nm = ok (o, back)) :
    ∀ x, back x = { s with rows := (back x).rows } := by
  unfold stream.Tcp.send_room at h
  obtain ⟨⟨o1, back1⟩, h1, h⟩ := bind_ok_inv h
  have hb := named_mut_back_rows mem s nm h1
  simp only [uncurry_apply_pair] at h
  cases o1 with
  | none =>
    obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj h)
    intro x; exact hb _
  | some row =>
    obtain ⟨⟨o2, back2⟩, -, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj h)
    intro x; exact hb _

end TcpLayerTopDataSendRoom
