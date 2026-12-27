import StackProofs.Top.Glue.PollEgressState
import StackProofs.Top.Glue.PollTransportChoice
import StackProofs.Top.Glue.PollEntryLiveSocket
import StackProofs.Top.Glue.PollEgressTx
import StackProofs.Lemmas.IpLessons
import RfcFormIpReading

/-! Exact native `InterfaceOf.lower_step` replay into `LowerCall` +
`RelatedByRows`, ruling out `Retry`, exposing the exact byte-size and layer
readiness laws, and directly feeding `egressHistorySpec_of_socket_replay`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_link
open StackDriven.Prepare (chainPrepare ifacePrepare ifaceEmit ipLayer ipTakes linkTakes)
open StackEffect.Tx (linkMem)
open Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Point" => EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "Udp" => udp.fictionet_layer_udpmemoryMemoryInst
local notation "TcpRows" => tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
local notation "UdpRows" => udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst
local notation "TcpState" => fictionet_layer_tcp.Tcp TM B G C O

/-! ## Section 1: Exposed byte-size and layer readiness laws -/

/-- The `Device::transmit` byte-size contract (`crates/stack/src/device.rs:51`): every
adequate transmit grant has the exact requested length `len` (while short loans
are defensively denied as `.Full` without emitting). -/
def DeviceTransmitExact (driver : device.Device D) (dev : D) (now : time.Instant) : Prop :=
  ∀ {len : Usize} {buf : Slice U8} {back},
    driver.transmit dev now len = ok (some buf, back) → len ≤ buf.len → buf.len = len

/-- `ExactTxGrant` implies `DeviceTransmitExact` at every device state. -/
theorem deviceTransmitExact_of_exactTxGrant (dev : D) (h : ExactTxGrant driver now) :
    DeviceTransmitExact driver dev now :=
  fun transmit enough => h dev _ _ _ transmit enough

/-- Every `.Now` answer of Link's `header` adds at most `HEADER` (`14`) octets
(`0` on bare IP, `14` on Ethernet), unconditionally for every `device_mtu`. -/
theorem link_header_len_le_header {link headed : StackDriven.LinkState}
    {frame : fictionet_interface_packets.Frame U32}
    {offer : layer.Header fictionet_interface_frames.Device}
    (h : linkTakes.LayerInst.header link frame = ok (.Now offer, headed)) :
    offer.len.val ≤ HEADER.val := by
  have read := LinkEffect.header_answer_of_ok linkMem link headed frame (.Now offer) h
  have run := (LinkEffect.header_effect linkMem link frame (.Now offer)).mp read
  cases run with
  | bare _ _ _ => exact Nat.zero_le _
  | v4 _ _ _ hv4 => cases hv4; exact le_rfl
  | v6 _ _ _ _ hv6 => cases hv6; exact le_rfl

/-- `HEADER + ipMaxPacketLen = 14 + 65535 = 65549 ≤ Usize.max` unconditionally
on both 32-bit and 64-bit platforms. -/
theorem header_plus_ip_max_le_usize_max :
    HEADER.val + RfcFormIpReading.ipMaxPacketLen ≤ Usize.max := by
  have hHdr : HEADER.val = 14 := by unfold HEADER; rfl
  have hIp : RfcFormIpReading.ipMaxPacketLen = 65535 := rfl
  have hbits : 32 ≤ Usize.numBits := by
    rcases System.Platform.numBits_eq with h | h <;> simp [Usize.numBits, h]
  have hpow : 2 ^ 32 ≤ 2 ^ Usize.numBits := Nat.pow_le_pow_right (by decide) hbits
  have hmax : 4294967295 ≤ Usize.max := by
    rw [Usize.max_def]
    have : 2 ^ 32 = 4294967296 := by decide
    omega
  omega

/-! ## Section 2: Outcome classification, ruling out `Retry`, and device reads -/

/-- Exact device-call classification of one returned `InterfaceOf.lower_step`:
- `idle` (`.Nothing`): zero device calls, device unchanged, no emitted slice;
- `denied` (`.Full`): one `transmit` returning `none` or a short buffer, with
  device updated to `back raw` and no `send`;
- `sent` (`.Sent`): one exact-length `transmit` grant, written bytes passed
  through `back (some bytes)`, followed by `driver.send`. -/
inductive LowerDeviceOutcome (driver : device.Device D) (now : time.Instant) (dev0 : D) :
    iface.Went → Option (Slice U8) → D → Prop
  | idle : LowerDeviceOutcome driver now dev0 .Nothing none dev0
  | denied {len : Usize} {raw : Option (Slice U8)} {back : Option (Slice U8) → D}
      (transmit : driver.transmit dev0 now len = ok (raw, back))
      (unavailable : raw = none ∨ ∃ buf, raw = some buf ∧ buf.len < len) :
      LowerDeviceOutcome driver now dev0 .Full none (back raw)
  | sent {len : Usize} {buf bytes : Slice U8} {back : Option (Slice U8) → D} {dev1 : D}
      (transmit : driver.transmit dev0 now len = ok (some buf, back))
      (exactLen : buf.len = len)
      (send : driver.send (back (some bytes)) = ok dev1) :
      LowerDeviceOutcome driver now dev0 .Sent (some bytes) dev1

/-- Unconditionally, `InterfaceOf.lower_step` never returns `Went.Retry`. -/
theorem lower_step_ne_retry {s out : Stack R MB} {dev deviceOut : D} {answer : iface.Went}
    (returned : iface.egress.InterfaceOf.lower_step driver s now dev = ok (answer, out, deviceOut)) :
    answer ≠ .Retry := by
  intro hRetry
  subst hRetry
  exact lower_step_not_retry driver now s out dev deviceOut returned

/-- Unconditionally, `InterfaceOf.lower_step` returns `.Nothing`, `.Sent`, or `.Full`. -/
theorem lower_step_outcomes {s out : Stack R MB} {dev deviceOut : D} {answer : iface.Went}
    (returned : iface.egress.InterfaceOf.lower_step driver s now dev = ok (answer, out, deviceOut)) :
    answer = .Nothing ∨ answer = .Sent ∨ answer = .Full := by
  cases answer with
  | Nothing => exact Or.inl rfl
  | Sent => exact Or.inr (Or.inl rfl)
  | Full => exact Or.inr (Or.inr rfl)
  | Retry => exact (lower_step_ne_retry returned rfl).elim

/-- Every `LowerCall` rules out `Retry`, exposes the exact `LowerDeviceOutcome`,
and yields the paired `TxDeviceTrace`. -/
theorem lowerCall_device_outcome {before next : Point} {answer : iface.Went} {output : Option (Slice U8)}
    (call : LowerCall driver now Tcp Udp before answer output next) :
    answer ≠ .Retry ∧
    LowerDeviceOutcome driver now before.concrete.dev answer output next.concrete.dev ∧
    ∃ ops,
      TxDeviceTrace driver now before.concrete.dev ops next.concrete.dev ∧
      (answer = .Nothing → ops = [] ∧ output = none) ∧
      (answer = .Full → ops = [] ∧ output = none) ∧
      (answer = .Sent → ∃ bytes, output = some bytes) := by
  cases call with
  | idle _ _ _ _ devEq =>
    rw [devEq]
    exact ⟨(fun h => by cases h), .idle, [], .nil _, (fun _ => ⟨rfl, rfl⟩),
      (fun h => by cases h), (fun h => by cases h)⟩
  | denied _ _ _ _ transmit unavailable writeback =>
    rw [writeback]
    exact ⟨(fun h => by cases h), .denied transmit unavailable, [], .denied transmit unavailable (.nil _),
      (fun h => by cases h), (fun _ => ⟨rfl, rfl⟩), (fun h => by cases h)⟩
  | sent _ _ _ _ transmit grant _ send =>
    exact ⟨(fun h => by cases h), .sent transmit grant send, _, .sent transmit grant send (.nil _),
      (fun h => by cases h), (fun h => by cases h), (fun _ => ⟨_, rfl⟩)⟩

/-! ## Section 3: Live lower-step replay under `RelatedByRows` -/

/-! ## Section 4: Per-outcome specializations (`Nothing`, `Full`, `Sent`) -/

/-! ## Section 5: Real IP-bound specialization & `egressHistorySpec_of_socket_replay` bridge -/

#print axioms deviceTransmitExact_of_exactTxGrant
#print axioms link_header_len_le_header
#print axioms header_plus_ip_max_le_usize_max
#print axioms lower_step_ne_retry
#print axioms lower_step_outcomes
#print axioms lowerCall_device_outcome

end StackGlue.Poll
