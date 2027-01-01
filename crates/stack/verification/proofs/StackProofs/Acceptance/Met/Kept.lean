import StackProofs.Acceptance.HeldBack.Host
import StackProofs.Acceptance.WrongSource
import StackProofs.Acceptance.WrongWay
import StackProofs.Effect.Iface.Asked

/-! # Datagrams that no clause lets the host keep, or take

Each example applies a theorem of `WrongKept`, `WrongWay` or `WrongSource` to concrete records, so its premises hold together. The
host is that of `HeldBack.Host`, 10.0.0.1/24; for `WrongSource` its interface has 192.168.1.1/24 too. -/

open Aeneas Aeneas.Std fictionet_core fictionet_stack
open IpLayerHost IpLayerTop FictionetSpec.Ip.Host

set_option autoImplicit false

namespace StackAccept.Met

open HeldBack (settings)

private def program : Program := { limit := 1500#usize, now := 0 }

private def addressing : iface.Addressing :=
  { StackEffect.noAddressing with
    v4 := Array.make 8#usize (⟨0x0A000001#u32, 24#u8⟩ :: List.replicate 7 ⟨0#u32, 0#u8⟩)
    n4 := 1#usize }

/-- No octets for port 53 of `address`, from `source`. -/
private def datagram (source address : addresses.Address) : Datagram where
  slot := 0#usize
  to_ := ⟨⟨address, 53#u16⟩, none⟩
  srcPort := 4000#u16
  options := []
  data := []
  hop := none
  df := .Dont
  source := source
  permitted := false

/-- The program left the source of a datagram for 10.0.0.9 to the host, and it still waits. -/
private def records : Records where
  ipLog := HeldBack.ipLog
  udpLog := [.accepted (datagram (.V4 (Array.make 4#usize [0#u8, 0#u8, 0#u8, 0#u8])) ten9)]

private theorem host (st : IpEvolvedState) (run : ControlRun settings.ip (ipStart settings) records.ipLog st) : OneAddress st :=
  HeldBack.one_address rfl run

example {o clock} : ¬ NothingLeft o settings records program False False addressing clock :=
  kept_refuted (slot := 0#usize) host rfl rfl ⟨rfl, rfl, rfl⟩ (HeldBack.waits_for_none rfl)

example {o clock} : ¬ NothingLeft o settings records program False False addressing clock :=
  asks_none_refuted (slot := 0#usize) rfl rfl fun _ => HeldBack.waits_for_none rfl

example {now h options data} : ¬ QueuedAs settings records (datagram ten1 far1) program addressing now h options data ⟨⟨far1, 53#u16⟩, none⟩ :=
  without_way_refuted host rfl rfl

private def both : iface.Addressing :=
  { StackEffect.noAddressing with
    v4 := Array.make 8#usize (⟨0x0A000001#u32, 24#u8⟩ :: ⟨0xC0A80101#u32, 24#u8⟩ :: List.replicate 6 ⟨0#u32, 0#u8⟩)
    n4 := 2#usize }

example {now h options data} : ¬ QueuedAs settings records (datagram ten1 near2) program both now h options data ⟨⟨near2, 53#u16⟩, some zero4⟩ :=
  far_source_refuted rfl rfl rfl rfl rfl

example {now h options data} : ¬ QueuedAs settings records (datagram zero4 near2) program both now h options data ⟨⟨near2, 53#u16⟩, some zero4⟩ :=
  zero_source_refuted rfl rfl rfl rfl rfl

end StackAccept.Met
