import StackProofs.Acceptance.HeldBack.Log
import StackProofs.Acceptance.WholeLog
import StackProofs.Acceptance.WrongSendRefused
import StackProofs.Effect.Iface.Asked

/-! # Refusals of a send that the theorems on them refuse

Each example applies a theorem of `WrongSendRefused` to one program and one record, so its premises hold together. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept.Met

open TcpProtoSpec TcpProtoSpec.HostForm
open HeldBack (settings offsets steps)
open Written (records connName)

private def program : Program where
  limit := 1500#usize
  now := 0
  nm := fun _ => some connName
  port := fun _ => some (0#usize, 4000#u16)
  udpQueues := fun _ => ⟨1#usize, 1472#usize⟩
private def socket : sockets.UdpHandle := ⟨1#u64, 0#u32⟩

/-- To 10.0.0.2, port 53. -/
private def to_ : sockets.udp.UdpTo := ⟨⟨.V4 (Array.make 4#usize [10#u8, 0#u8, 0#u8, 2#u8]), 53#u16⟩, none⟩

private def waits : Datagram where
  slot := 0#usize
  to_ := to_
  srcPort := 4000#u16
  options := []
  data := []
  hop := none
  df := .Dont
  source := ten1
  permitted := false

/-- One datagram waits in the socket's queue, which holds one: another has no room now, and is not too large. -/
example {now} : DatagramRefused settings { udpLog := [.accepted waits] } program StackEffect.noAddressing now socket 1472 to_ .WouldBlock ∧
    ¬ DatagramRefused settings { udpLog := [.accepted waits] } program StackEffect.noAddressing now socket 1472 to_ .TooLarge :=
  ⟨.full 0#usize 4000#u16 rfl (by decide) (.inl (by simp [program, waiting, acceptedIn, waits])),
    large_refusal_refuted _ _ _ _ _ _ _ rfl rfl _ (by decide) (by decide) (by decide)⟩

/-- To the host itself, 10.0.0.1. -/
private def own : sockets.udp.UdpTo := ⟨⟨ten1, 53#u16⟩, none⟩

example {now} : ¬ DatagramRefused { settings with medium := .Ethernet } (records (steps false .none)) program
    StackEffect.noAddressing now socket 1472 own .TooLarge := by
  refine inside_refusal_refuted _ _ _ _ _ _ _ _ ?_ ?_ (by decide) (by decide)
  · obtain ⟨st, run⟩ := HeldBack.host_runs (r := records (steps false .none)) rfl
    refine ⟨st, run, nofun, .inl (List.any_eq_true.mpr ⟨(0x0A000001#u32, 24#u8), ?_, by decide +kernel⟩)⟩
    exact List.mem_map.mpr ⟨_, (HeldBack.one_address rfl run).addrs ▸ List.mem_singleton_self _, rfl⟩
  · rintro ⟨st, -, more⟩
    have mtu : (st.hostConfig settings.ip).mtu4 = 1500 := rfl
    have least : (st.hostConfig settings.ip).emtu4 = 1500 := rfl
    change IpLayerTop.receives4 (st.hostConfig settings.ip) st.q < 1500 at more
    unfold IpLayerTop.receives4 FictionetSpec.Ip.Host.Whole.emtu4Of at more
    split at more <;> omega

/-- The connection of `HeldBack.Log` has not ended, and its user gave four octets. -/
private theorem going : ended (proj (entries (eventsOf (records (steps false .none)) connName))) = false := by decide +kernel

private theorem takes_data {h} : ¬ TakesNoData offsets settings (records (steps false .none)) program h := fun no => by
  obtain ⟨_, _, -, -, -, -, not_⟩ := (no _ rfl).whole going
  exact not_ ⟨by decide +kernel, going, by decide +kernel⟩

/-- One event acknowledges fewer than 2^32 octets. -/
private theorem acked_le (a : Agreed) (p : List Event) : ackedStreamOffset a p ≤ 2 ^ 32 * (withPrefix p).length := by
  unfold ackedStreamOffset
  induction withPrefix p using List.reverseRecOn with
  | nil => exact Nat.zero_le _
  | append_singleton before e ih =>
    rw [List.foldl_append, List.length_append]
    dsimp only [List.foldl, List.length_singleton] at ih ⊢
    have := ((sndStep a (sndState a e.1) e).una - (sndState a e.1).una).toNat_lt
    split <;> omega

/-- So after so few events nearly all positions are left. -/
private theorem positions_left {h} : ¬ PositionsUsed offsets settings (records (steps false .none)) program h := by
  rintro ⟨_, is, now⟩
  cases is
  obtain ⟨_, c, -, -, -, -, used⟩ := now.whole going
  exact absurd (used.trans (Nat.add_le_add_right (acked_le _ _) _)) (by decide +kernel)

example {h count} : ¬ SendRefused offsets settings (records (steps false .none)) program h count .InvalidState :=
  early_refusal_refuted _ _ _ _ _ _ takes_data positions_left

end StackAccept.Met
