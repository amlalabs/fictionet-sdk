import FictionetLayerTcp
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Tcp.TakeOwed
import TcpLayer.Effect.Tcp.WriteChosen
import TcpLayer.Effect.Tcp.WriteReset
import TcpLayer.Effect.Tcp.WriteResetFrame

/-! # Writing a chosen segment keeps the host's generation

`write_chosen` (the layer's `emit`) steps the clock, then writes the owed reset
or the prepared row's segment. None of these names a connection, so none moves
`Tcp.generation`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerGeneration

open TcpLayerScoreboard (ok_inj bind_ok_inv)

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

theorem step_clock_generation {s s' : Tcp M Bf Rn Rw Ow} {now n : U64}
    (h : Tcp.step_clock mem s now = ok (n, s')) : s'.generation = s.generation := by
  obtain ⟨-, rfl⟩ := TcpLayerStepClock.step_clock_ok mem h
  rfl

theorem take_owed_generation {s s' : Tcp M Bf Rn Rw Ow} {o : Owed}
    (h : Tcp.take_owed mem s = ok (o, s')) : s'.generation = s.generation := by
  simp only [TcpEffect.Tcp.take_owed_eq] at h
  iterate 6 obtain ⟨_, -, h⟩ := bind_ok_inv h
  split at h <;> (obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj h)) <;> rfl

theorem take_owed_cookies {s s' : Tcp M Bf Rn Rw Ow} {o : Owed}
    (h : Tcp.take_owed mem s = ok (o, s')) : s'.cookies = s.cookies := by
  simp only [TcpEffect.Tcp.take_owed_eq] at h
  iterate 6 obtain ⟨_, -, h⟩ := bind_ok_inv h
  split at h <;> (obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj h)) <;> rfl

theorem take_owed_cookie_ack_mtu {s s' : Tcp M Bf Rn Rw Ow} {o : Owed}
    (h : Tcp.take_owed mem s = ok (o, s')) : s'.cookie_ack_mtu = s.cookie_ack_mtu := by
  simp only [TcpEffect.Tcp.take_owed_eq] at h
  iterate 6 obtain ⟨_, -, h⟩ := bind_ok_inv h
  split at h <;> (obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj h)) <;> rfl

theorem take_owed_device_mtu {s s' : Tcp M Bf Rn Rw Ow} {o : Owed}
    (h : Tcp.take_owed mem s = ok (o, s')) : s'.device_mtu = s.device_mtu := by
  simp only [TcpEffect.Tcp.take_owed_eq] at h
  iterate 6 obtain ⟨_, -, h⟩ := bind_ok_inv h
  split at h <;> (obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj h)) <;> rfl

theorem write_reset_generation {s s' : Tcp M Bf Rn Rw Ow} {out out' : Slice U8}
    (h : Tcp.write_reset mem s out = ok (s', out')) : s'.generation = s.generation := by
  obtain ⟨_, s1, h1, hs⟩ := TcpEffect.write_reset_frame h
  have g := take_owed_generation h1
  rcases hs with rfl | rfl <;> exact g

theorem write_reset_cookies {s s' : Tcp M Bf Rn Rw Ow} {out out' : Slice U8}
    (h : Tcp.write_reset mem s out = ok (s', out')) : s'.cookies = s.cookies := by
  obtain ⟨_, s1, h1, hs⟩ := TcpEffect.write_reset_frame h
  have g := take_owed_cookies h1
  rcases hs with rfl | rfl <;> exact g

theorem write_reset_cookie_ack_mtu {s s' : Tcp M Bf Rn Rw Ow} {out out' : Slice U8}
    (h : Tcp.write_reset mem s out = ok (s', out')) : s'.cookie_ack_mtu = s.cookie_ack_mtu := by
  obtain ⟨_, s1, h1, hs⟩ := TcpEffect.write_reset_frame h
  have g := take_owed_cookie_ack_mtu h1
  rcases hs with rfl | rfl <;> exact g

theorem write_reset_device_mtu {s s' : Tcp M Bf Rn Rw Ow} {out out' : Slice U8}
    (h : Tcp.write_reset mem s out = ok (s', out')) : s'.device_mtu = s.device_mtu := by
  obtain ⟨_, s1, h1, hs⟩ := TcpEffect.write_reset_frame h
  have g := take_owed_device_mtu h1
  rcases hs with rfl | rfl <;> exact g

theorem write_chosen_generation {s s' : Tcp M Bf Rn Rw Ow} {now : U64} {out out' : Slice U8}
    (h : Tcp.write_chosen mem s now out = ok (s', out')) : s'.generation = s.generation := by
  simp only [TcpEffect.Tcp.write_chosen_eq] at h
  obtain ⟨⟨_, s1⟩, h1, h⟩ := bind_ok_inv h
  rw [← step_clock_generation h1]
  simp only [uncurry_apply_pair] at h
  split at h
  · obtain ⟨rfl, -⟩ := Prod.mk.inj (ok_inj h); rfl
  · obtain ⟨⟨s2, _⟩, h2, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    have h2g := write_reset_generation h2
    obtain ⟨rfl, -⟩ := Prod.mk.inj (ok_inj h); exact h2g
  · obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    split at h <;> (obtain ⟨rfl, -⟩ := Prod.mk.inj (ok_inj h)) <;> rfl
end TcpLayerGeneration
