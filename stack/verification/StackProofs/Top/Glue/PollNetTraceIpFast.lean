import LinkLayer.Top.ArriveReads
import StackProofs.Lemmas.OctetReads
import StackProofs.Top.Glue.PollNetTraceIpParts

/-! # The fast deliveries make the calls of IP that the general one makes

The receive loop hands a unicast IPv4 frame to IP past Link's `arrive`. `bareFrameCalls` and
`etherFrameCalls` follow those two native functions branch by branch. On their medium each
lists the very calls `frameCalls` lists. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_link

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {U : Type} (up : Upper U)

local notation "Calls" => List (IpCallAt R MB)
local notation "linkMem" => StackEffect.Tx.linkMem

/-- `Stack.deliver_frame_ip`: an IPv4 packet within the receive limit goes to IP at once. -/
def bareFrameCalls (s : Stack R MB) (u : U) (frame : Slice U8) : Result Calls := do
  let empty ← core.slice.Slice.is_empty frame
  if empty then frameCalls up s u frame
  else do
    let limit ← Link.impl.receive_limit linkMem s.link
    if Slice.len frame <= limit then do
      let first ← Slice.index_usize frame 0#usize
      let version ← first >>> 4#i32
      if version = 4#u8 then packetCalls up s.ip u s.last_now (.Packet (.Ipv4 frame .Unicast))
      else frameCalls up s u frame
    else frameCalls up s u frame

/-- The test of `Stack.deliver_frame_eth` on the header: IPv4, not a group, to this station. -/
def etherHere (address : Array U8 6#usize) (frame : Slice U8) : Result Bool := do
  let kind0 ← Slice.index_usize frame 12#usize
  let kind1 ← Slice.index_usize frame 13#usize
  let kind ← lift (core.num.U16.from_be_bytes (Array.make 2#usize [kind0, kind1]))
  let to0 ← Slice.index_usize frame 0#usize
  let group ← lift (to0 &&& 1#u8)
  let to1 ← Slice.index_usize frame 1#usize
  let to2 ← Slice.index_usize frame 2#usize
  let to3 ← Slice.index_usize frame 3#usize
  let first ← lift (core.num.U32.from_be_bytes (Array.make 4#usize [to0, to1, to2, to3]))
  let own0 ← Array.index_usize address 0#usize
  let own1 ← Array.index_usize address 1#usize
  let own2 ← Array.index_usize address 2#usize
  let own3 ← Array.index_usize address 3#usize
  let ownFirst ← lift (core.num.U32.from_be_bytes (Array.make 4#usize [own0, own1, own2, own3]))
  let to4 ← Slice.index_usize frame 4#usize
  let to5 ← Slice.index_usize frame 5#usize
  let last ← lift (core.num.U16.from_be_bytes (Array.make 2#usize [to4, to5]))
  let own4 ← Array.index_usize address 4#usize
  let own5 ← Array.index_usize address 5#usize
  let ownLast ← lift (core.num.U16.from_be_bytes (Array.make 2#usize [own4, own5]))
  ok (((kind = 2048#u16) && (group = 0#u8)) && (first = ownFirst) && (last = ownLast))

/-- `Stack.deliver_frame_eth`: such a frame, of an ordinary length, has its payload go to IP at once. -/
def etherFrameCalls (s : Stack R MB) (u : U) (frame : Slice U8) : Result Calls := do
  if Slice.len frame >= MIN_FRAME then
    if Slice.len frame <= ENVELOPE then do
      let limit ← Link.impl.receive_limit linkMem s.link
      if Slice.len frame <= limit then do
        let here ← etherHere s.link.address frame
        if here then do
          let payload ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) frame
            { start := HEADER }
          packetCalls up s.ip u s.last_now (.Packet (.Ipv4 payload .Unicast))
        else frameCalls up s u frame
      else frameCalls up s u frame
    else frameCalls up s u frame
  else frameCalls up s u frame

/-- The calls of the receive loop's own branch. -/
def branchFrameCalls (isIp acquiring : Bool) (s : Stack R MB) (u : U) (frame : Slice U8) : Result Calls :=
  if acquiring then frameCalls up s u frame
  else if isIp then bareFrameCalls up s u frame
  else etherFrameCalls up s u frame

/-- What Link hands up, IP is given. -/
private theorem frameCalls_up {s : Stack R MB} {u : U} {frame : Slice U8} {link : StackEffect.DrainLink}
    {packet : fictionet_interface_packets.ToIp (Slice U8)}
    (arrives : StackDriven.Prepare.linkTakes.arrive s.link s.last_now { bytes := frame } = ok (.Up packet, link)) :
    frameCalls up s u frame = packetCalls up s.ip u s.last_now packet := by
  unfold frameCalls
  rw [arrives]
  simp only [bind_ok, uncurry_apply_pair]

theorem bareFrameCalls_eq (s : Stack R MB) (u : U) (frame : Slice U8) (medium : s.link.medium = .Ip) :
    bareFrameCalls up s u frame = frameCalls up s u frame := by
  unfold bareFrameCalls
  cases bytes : frame.val with
  | nil =>
    have empty : core.slice.Slice.is_empty frame = ok true := by
      simp [core.slice.Slice.is_empty, Slice.length, bytes]
    simp only [empty, bind_ok, ↓reduceIte]
  | cons first rest =>
    have nonempty : core.slice.Slice.is_empty frame = ok false := by
      simp [core.slice.Slice.is_empty, Slice.length, bytes]
    have byte : Slice.index_usize frame 0#usize = ok first := by
      simp [Slice.index_usize, Slice.getElem?_Usize_eq, bytes]
    have limit : Link.impl.receive_limit linkMem s.link = ok s.link.receive_limit := rfl
    simp only [nonempty, bind_ok, Bool.false_eq_true, ↓reduceIte, limit]
    by_cases fits : Slice.len frame ≤ s.link.receive_limit
    swap
    · simp only [fits, ↓reduceIte]
    simp only [fits, ↓reduceIte, byte, bind_ok]
    obtain ⟨version, shift, value, _⟩ := LinkStationSend.ok_of_spec
      (U8.ShiftRight_IScalar_spec (x := first) (y := 4#i32) (by decide) (by decide))
    rw [shift, bind_ok]
    by_cases ipv4 : version = 4#u8
    swap
    · simp only [ipv4, ↓reduceIte]
    subst version
    have four : first.val / 16 = 4 := by simpa [Nat.shiftRight_eq_div_pow] using value.symm
    have arrives := LinkLayerTop.arrive_bare_ipv4 (s := s.link) medium fits ⟨first, by simp [bytes], four⟩ s.last_now
    simp only [↓reduceIte]
    exact (frameCalls_up up arrives).symm

/-- What the fast test finds: the link's own unicast address, and the type of IPv4. -/
private theorem etherHere_reads {address : Array U8 6#usize} {frame : Slice U8} (long : 60 ≤ frame.length)
    (here : etherHere address frame = ok true) : (∀ i < 6, frame.val[i]! = address.val[i]!) ∧
      frame.val[0]! &&& 1#u8 = 0#u8 ∧ frame.val[12]! = 8#u8 ∧ frame.val[13]! = 0#u8 := by
  have index (i : Usize) (small : i.val < 14) := OctetReads.slice_index_eq frame i (by omega)
  unfold etherHere at here
  simp (disch := decide) only [index, OctetReads.array_index_eq, lift, bind_ok, ok.injEq] at here
  simp only [Bool.and_eq_true, decide_eq_true_eq] at here
  obtain ⟨⟨⟨kind, unicast⟩, first⟩, last⟩ := here
  have kindEq : core.num.U16.from_be_bytes (Array.make 2#usize [8#u8, 0#u8] (by decide)) = 2048#u16 := by decide
  have kindBytes := congrArg Array.val (OctetReads.u16_from_be_bytes_inj (kind.trans kindEq.symm))
  have firstBytes := congrArg Array.val (AddressOctets.u32_from_be_bytes_inj _ _ first)
  have lastBytes := congrArg Array.val (OctetReads.u16_from_be_bytes_inj last)
  simp only [Array.make_val, List.cons.injEq, and_true] at kindBytes firstBytes lastBytes
  refine ⟨fun i small => ?_, unicast, kindBytes⟩
  interval_cases i
  exacts [firstBytes.1, firstBytes.2.1, firstBytes.2.2.1, firstBytes.2.2.2, lastBytes.1, lastBytes.2]

theorem etherFrameCalls_eq (s : Stack R MB) (u : U) (frame : Slice U8) (medium : s.link.medium = .Ethernet) :
    etherFrameCalls up s u frame = frameCalls up s u frame := by
  unfold etherFrameCalls
  by_cases minimum : frame.len ≥ MIN_FRAME
  swap
  · simp only [minimum, ↓reduceIte]
  by_cases envelope : frame.len ≤ ENVELOPE
  swap
  · simp only [minimum, envelope, ↓reduceIte]
  have limit : Link.impl.receive_limit linkMem s.link = ok s.link.receive_limit := rfl
  by_cases fits : frame.len ≤ s.link.receive_limit
  swap
  · simp only [minimum, envelope, limit, fits, bind_ok, ↓reduceIte]
  have long : 60 ≤ frame.length := by simpa [MIN_FRAME] using minimum
  simp only [minimum, envelope, limit, fits, bind_ok, ↓reduceIte]
  obtain ⟨here, test⟩ : ∃ here, etherHere s.link.address frame = ok here := by
    have index (i : Usize) (small : i.val < 14) := OctetReads.slice_index_eq frame i (by omega)
    unfold etherHere
    simp (disch := decide) only [index, OctetReads.array_index_eq, lift, bind_ok]
    exact ⟨_, rfl⟩
  rw [test, bind_ok]
  cases here with
  | false => simp only [Bool.false_eq_true, ↓reduceIte]
  | true =>
    obtain ⟨own, unicast, ipv4⟩ := etherHere_reads long test
    obtain ⟨payload, slice, _, _⟩ := LinkStationSend.ok_of_spec
      (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec
        ({ start := HEADER } : core.ops.range.RangeFrom Usize) frame (by
          have header : HEADER.val = 14 := by simp [HEADER]
          rw [header]; omega))
    have arrives := LinkLayerTop.arrive_own_ipv4 medium fits long (by simpa [ENVELOPE] using envelope) own unicast ipv4 slice
      s.last_now
    change core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) frame
      { start := HEADER } = _ at slice
    simp only [↓reduceIte, slice, bind_ok]
    exact (frameCalls_up up arrives).symm

/-- **The branch of the receive loop makes no difference to the calls of IP.** -/
theorem branchFrameCalls_eq {isIp acquiring : Bool} (s : Stack R MB) (u : U) (frame : Slice U8)
    (medium : acquiring = false → (isIp = true → s.link.medium = .Ip) ∧ (isIp = false → s.link.medium = .Ethernet)) :
    branchFrameCalls up isIp acquiring s u frame = frameCalls up s u frame := by
  unfold branchFrameCalls
  cases acquiring with
  | true => rfl
  | false =>
    obtain ⟨bare, ether⟩ := medium rfl
    cases isIp with
    | true => exact bareFrameCalls_eq up s u frame (bare rfl)
    | false => exact etherFrameCalls_eq up s u frame (ether rfl)

#print axioms branchFrameCalls_eq

end StackGlue.Poll
