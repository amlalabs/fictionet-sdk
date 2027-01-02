import StackProofs.Top.Glue.PollLoopbackStorage
import StackProofs.Top.Glue.PollInterfaceConstructor

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory} {arenas : lm.Arenas}
  {im : IpMemory} {ipArenas : im.Arenas}

namespace StackGlue.Poll

/-- Frames visible to the bare-IP loopback receiver and the frame currently
written through the transmit view. -/
structure BareIpLoopbackState where
  queue : List (Slice U8)
  pending : Option (Slice U8)

private def zeroFrame (len : Usize) : Slice U8 :=
  Slice.from (List.replicate len.val 0#u8) (by rw [List.length_replicate]; scalar_tac)

private theorem zeroFrame_len (len : Usize) : (zeroFrame len).len = len := by
  apply UScalar.eq_of_val_eq
  simp [zeroFrame, Slice.len, Slice.from_val]

private theorem exactFrame (len : Usize) : len ≤ (zeroFrame len).len :=
  le_of_eq (zeroFrame_len len).symm

/-- A bare-IP device that makes the actual written frame visible to its
receiver only after `send`, then removes it on `release`. -/
def bareIpLoopbackDevice : device.Device BareIpLoopbackState where
  capabilities := fun _ => ok ⟨.Ip, 1500#usize, true⟩
  receive := fun s _ => ok (s.queue.head?, s)
  release := fun s => ok { s with queue := s.queue.tail }
  transmit := fun s _ len =>
    ok (some (grantUsedPrefix (zeroFrame len) len (exactFrame len)),
      fun frame => { s with pending := frame })
  send := fun s =>
    match s.pending with
    | none => ok s
    | some frame => ok { queue := s.queue ++ [frame], pending := none }

/-- The interface where an egress loop begins, and after one that sent nothing. -/
abbrev loopBegun (s : ifaceOn! lm im) : ifaceOn! lm im := { s with local_turns := 0#u8, stack.sent := false }

/-- All transmit calls lend the exact requested extent. -/
def bareIpLoopbackStorage : LoopbackStorageSpec bareIpLoopbackDevice where
  backing := fun _ len => zeroFrame len
  backingFits := fun _ _ len _ _ _ => exactFrame len
  exactSlice := by
    intro s now len buf back run
    change ok (some (grantUsedPrefix (zeroFrame len) len (exactFrame len)),
      fun frame => { s with pending := frame }) = ok (some buf, back) at run
    exact (Option.some.inj (congrArg Prod.fst (Result.ok_injective run))).symm

/-- Starting from an empty loopback, the actual transmit writeback and
send return exactly the written frame to receive. The receive view itself
keeps the frame queued, and release removes it. -/
theorem bare_ip_loopback_round_trip (now : fictionet_core.Time) (frame : Slice U8) :
    ∃ (buf : Slice U8) (put : Option (Slice U8) → BareIpLoopbackState) (queued : BareIpLoopbackState),
      bareIpLoopbackDevice.transmit ⟨[], none⟩ now frame.len = ok (some buf, put) ∧
      buf.len = frame.len ∧
      bareIpLoopbackDevice.send (put (some frame)) = ok queued ∧
      bareIpLoopbackDevice.receive queued now = ok (some frame, queued) ∧
      bareIpLoopbackDevice.release queued = ok ⟨[], none⟩ := by
  let buf := grantUsedPrefix (zeroFrame frame.len) frame.len (exactFrame frame.len)
  let put : Option (Slice U8) → BareIpLoopbackState := fun pending => ⟨[], pending⟩
  let queued : BareIpLoopbackState := ⟨[frame], none⟩
  exact ⟨buf, put, queued, rfl, grantUsedPrefix_len _ _ _, rfl, rfl, rfl⟩

/-- The empty device lends an exact-sized transmit slice and stores all
octets passed to the native send callback as the first receive frame. -/
theorem bare_ip_loopback_transmit (now : fictionet_core.Time) (len : Usize) :
    ∃ (buf : Slice U8) (put : Option (Slice U8) → BareIpLoopbackState),
      bareIpLoopbackDevice.transmit ⟨[], none⟩ now len = ok (some buf, put) ∧
      buf.len = len ∧
      ∀ frame, bareIpLoopbackDevice.send (put (some frame)) = ok ⟨[frame], none⟩ := by
  exact ⟨grantUsedPrefix (zeroFrame len) len (exactFrame len), _, rfl, grantUsedPrefix_len _ _ _, fun _ => rfl⟩

/-- The standard bare-IP interface can be constructed with the same empty
loopback device used for the exact round trip. -/
theorem bare_ip_loopback_interface (room : StackEffect.LinkRoom arenas) (ipRoom : StackDifftest.ArenasSuit ipArenas 1500) (sources : fictionet_layer_link.Sources)
    (ports : entropy.PortSource) (ipv4Ids : fictionet_core.entropy.Ipv4IdKey) (now : fictionet_core.Time) :
    ∃ (s : ifaceOn! lm im),
      iface.InterfaceOf.new lm.mem im.mem bareIpLoopbackDevice arenas ipArenas none sources ports ipv4Ids 1500#usize
        ⟨[], none⟩ now = ok (some s, ⟨[], none⟩) ∧ s.cx.device_ip_mtu = 1500#u32 :=
  standard_bare_ip_interface_constructor room ipRoom bareIpLoopbackDevice ⟨[], none⟩ true sources ports ipv4Ids now rfl

#print axioms BareIpLoopbackState
#print axioms bareIpLoopbackDevice
#print axioms bareIpLoopbackStorage
#print axioms bare_ip_loopback_round_trip
#print axioms bare_ip_loopback_interface

end StackGlue.Poll
