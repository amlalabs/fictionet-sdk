import LinkLayer.Effect.ReceiveLimit.Drops
import LinkLayer.Effect.ReceiveLimit.TimersBase
import LinkLayer.Effect.Advance
import LinkLayer.Effect.Arrive

/-! The native receive limit is checked before decoding, independently of the
Link state used by the frame decoder. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_link
open LinkEffect LinkLayerState

set_option autoImplicit false

namespace LinkReceiveLimit

local notation "arrive" =>
  Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.arrive Mem

/-- An over-limit packet does not go to IP. The native result is the original
bare-IP Link, or the Ethernet Link after just the call-clock advance. -/
theorem public_receive_over_limit {link out : ArrayLink} {now : U64}
    {frame : fictionet_interface_frames.Wire (Slice U8)}
    {answer : layer.Arrival (fictionet_interface_packets.ToIp (Slice U8))
      fictionet_interface_frames.Device}
    (over : link.receive_limit.val < frame.bytes.length)
    (ran : arrive link now frame = ok (answer, out)) :
    answer = .Done ∧
      ((link.medium = .Ip ∧ out = link) ∨
        (link.medium = .Ethernet ∧ out = advancedLink link (Machines.callNow now))) := by
  obtain ⟨done, received⟩ := receive_limit_drops over ran
  refine ⟨done, received.imp ?_ ?_⟩
  · rintro ⟨medium, same⟩
    exact ⟨medium, same⟩
  · rintro ⟨medium, clock, normalized, advanced⟩
    rw [Machines.call_time_eq] at normalized
    obtain rfl := Library.ok_inj normalized
    rw [advance_eq] at advanced
    exact ⟨medium, (Library.ok_inj advanced).symm⟩

/-- A fitting frame on bare IP has the same native answer after projecting the
Link to the unbounded receive policy. The actual returned Link keeps its finite
limit. -/
theorem public_receive_fitting_ip {link out : ArrayLink} {now : U64}
    {frame : fictionet_interface_frames.Wire (Slice U8)}
    {answer : layer.Arrival (fictionet_interface_packets.ToIp (Slice U8))
      fictionet_interface_frames.Device}
    (medium : link.medium = .Ip) (fits : frame.bytes.length ≤ link.receive_limit.val)
    (ran : arrive link now frame = ok (answer, out)) :
    out = link ∧
      arrive { link with receive_limit := core.num.Usize.MAX } now frame =
        ok (answer, { out with receive_limit := core.num.Usize.MAX }) := by
  obtain ⟨read, same⟩ := receive_limit_admits_ip medium fits ran
  have outEq : out = link := same
  refine ⟨outEq, ?_⟩
  let unlimited : ArrayLink := { link with receive_limit := core.num.Usize.MAX }
  have read' : arrive_ip frame.bytes (decide (unlimited.device_mtu < nd.MIN_LINK_MTU)) = ok answer := read
  change arrive unlimited now frame = ok (answer, { out with receive_limit := core.num.Usize.MAX })
  rw [arrive_ip_eq Mem unlimited now (Machines.callNow now) frame (Machines.call_time_eq now)
    medium (slice_len_not_gt_max frame.bytes), read', Std.bind_ok, outEq]
  change ok (answer, { unlimited with medium := .Ip }) = ok (answer, unlimited)
  have unboundedMedium : unlimited.medium = .Ip := medium
  rw [← unboundedMedium]

/-- The fast IPv4 branch uses the same actual clock advance and the same frame
when the receive policy is projected to its maximum. -/
theorem public_receive_fitting_ethernet_fast4
    {link advanced : ArrayLink} {now clock : U64}
    {frame : fictionet_interface_frames.Wire (Slice U8)} {packet : Slice U8}
    (time : layer.call_time now = ok clock) (medium : link.medium = .Ethernet)
    (ran : Link.advance Mem { link with medium := .Ethernet } clock = ok advanced)
    (fast : Link.unicast4_here Mem advanced frame.bytes = ok true)
    (read : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
      frame.bytes { start := HEADER } = ok packet) :
    arrive { link with receive_limit := core.num.Usize.MAX } now frame =
      ok (.Up (.Packet (.Ipv4 packet .Unicast)), { advanced with receive_limit := core.num.Usize.MAX }) := by
  have same : Link.advance Mem { link with receive_limit := core.num.Usize.MAX, medium := .Ethernet } clock =
      ok { advanced with receive_limit := core.num.Usize.MAX } := by
    rw [advance_eq] at ran ⊢
    rw [← Library.ok_inj ran]
    rfl
  exact (arrive_effect Mem _ now frame _).mpr
    (.fast4 time medium same (slice_len_not_gt_max frame.bytes) fast read)

/-- The RFC comparison state uses the physical Link fields and a maximum
receive limit. The public state still holds the actual limit. -/
def unboundedReceive (link : ArrayLink) : ArrayLink :=
  { link with receive_limit := core.num.Usize.MAX }

/-- The Ethernet client case is the remaining local call that can write Link
state after the receive-limit check. -/
def ReceivePolicyClient (limit : Usize) : Prop :=
  ∀ {link out : ArrayLink} {source : Std.Array U8 6#usize} {kind : U16}
    {cast : fictionet_interface_packets.LinkCast} {bytes : Slice U8}
    {answer : layer.Arrival (fictionet_interface_packets.ToIp (Slice U8))
      fictionet_interface_frames.Device},
    Link.client Mem link source kind cast bytes = ok (answer, out) →
      Link.client Mem (withLimit limit link) source kind cast bytes =
        ok (answer, withLimit limit out) ∧ out.receive_limit = link.receive_limit

/-- These are the two native client operations that can change Link state. -/
structure ReceivePolicyControl (limit : Usize) : Prop where
  arp : ∀ {link out : ArrayLink} {bytes : Slice U8},
    Link.arp_frame Mem link bytes = ok out →
      Link.arp_frame Mem (withLimit limit link) bytes = ok (withLimit limit out) ∧
        out.receive_limit = link.receive_limit
  discover : ∀ {link out : ArrayLink} {now : U64} {source : Std.Array U8 6#usize}
    {bytes : Slice U8} {handled : Bool},
    discovery.Link.discovery Mem link now source bytes = ok (handled, out) →
      discovery.Link.discovery Mem (withLimit limit link) now source bytes =
        ok (handled, withLimit limit out) ∧ out.receive_limit = link.receive_limit

theorem ReceivePolicyControl.client {limit : Usize} (control : ReceivePolicyControl limit) :
    ReceivePolicyClient limit := by
  intro before after source kind cast bytes answer run
  have sent : Link.sent_here Mem (withLimit limit before) source kind cast =
      Link.sent_here Mem before source kind cast := rfl
  have disabled : Link.ipv6_disabled Mem (withLimit limit before) =
      Link.ipv6_disabled Mem before := rfl
  have clock : (withLimit limit before).now = before.now := rfl
  unfold Link.client at run ⊢
  rw [sent]
  obtain ⟨_, localRun, run⟩ := Library.bind_ok_inv run
  rw [localRun, Std.bind_ok]
  split at run <;> rename_i station <;> simp only [station, ↓reduceIte]
  · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    exact ⟨rfl, rfl⟩
  · obtain ⟨value, input, run⟩ := Library.bind_ok_inv run
    rw [input, Std.bind_ok]
    cases value with
    | none =>
      by_cases arp : kind = ARP
      · simp only [arp, ↓reduceIte] at run ⊢
        obtain ⟨_, received, run⟩ := Library.bind_ok_inv run
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
        obtain ⟨projected, same⟩ := control.arp received
        rw [projected, Std.bind_ok]
        exact ⟨rfl, same⟩
      · simp only [arp, ↓reduceIte] at run ⊢
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
        exact ⟨rfl, rfl⟩
    | some packet =>
      by_cases six : kind = IPV6
      · simp only [six, ↓reduceIte] at run ⊢
        rw [disabled]
        obtain ⟨_, ready, run⟩ := Library.bind_ok_inv run
        rw [ready, Std.bind_ok]
        split at run <;> rename_i off <;> simp only [off, ↓reduceIte]
        · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
          exact ⟨rfl, rfl⟩
        · obtain ⟨⟨handled, next⟩, discovered, run⟩ := Library.bind_ok_inv run
          obtain ⟨projected, same⟩ := control.discover discovered
          rw [clock, projected, Std.bind_ok]
          cases handled <;> simp only [Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at run ⊢ <;>
            obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run <;> exact ⟨rfl, same⟩
      · simp only [six, ↓reduceIte] at run ⊢
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
        exact ⟨rfl, rfl⟩

/-- A native setter changes the actual receive policy. Its comparison Link
has the same fields before and after the write. -/
theorem unboundedReceive_set {link out : ArrayLink} {limit : Usize}
    (run : Link.set_receive_limit Mem link limit = ok out) :
    out.receive_limit = limit ∧ unboundedReceive out = unboundedReceive link := by
  unfold Link.set_receive_limit at run
  obtain rfl := (Library.ok_inj run).symm
  exact ⟨rfl, rfl⟩

private theorem unbounded_advance {limit : Usize} {before after : ArrayLink} {now : U64}
    (run : Link.advance Mem before now = ok after) :
    Link.advance Mem (withLimit limit before) now = ok (withLimit limit after) ∧
      after.receive_limit = before.receive_limit := by
  rw [advance_eq] at run ⊢
  obtain rfl := (Library.ok_inj run).symm
  exact ⟨rfl, rfl⟩

private theorem unbounded_short {limit : Usize} (client : ReceivePolicyClient limit)
    {before after : ArrayLink} {bytes : Slice U8}
    {answer : layer.Arrival (fictionet_interface_packets.ToIp (Slice U8))
      fictionet_interface_frames.Device}
    (run : Link.arrive_short Mem before bytes = ok (answer, after)) :
    Link.arrive_short Mem (withLimit limit before) bytes = ok (answer, withLimit limit after) ∧
      after.receive_limit = before.receive_limit := by
  unfold Link.arrive_short at run ⊢
  rw [show (withLimit limit before).address = before.address from rfl]
  obtain ⟨_, complete, run⟩ := Library.bind_ok_inv run
  rw [complete, Std.bind_ok]
  split at run <;> rename_i branch <;> simp only [branch, ↓reduceIte]
  · iterate 6
      obtain ⟨_, read, run⟩ := Library.bind_ok_inv run
      rw [read, Std.bind_ok]
    split at run <;> rename_i branch <;> simp only [branch, ↓reduceIte]
    · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
      exact ⟨rfl, rfl⟩
    · iterate 15
        obtain ⟨_, read, run⟩ := Library.bind_ok_inv run
        rw [read, Std.bind_ok]
      split at run <;> rename_i branch <;> simp only [branch, ↓reduceIte]
      · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
        exact ⟨rfl, rfl⟩
      · obtain ⟨_, read, run⟩ := Library.bind_ok_inv run
        rw [read, Std.bind_ok]
        exact client run
  · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    exact ⟨rfl, rfl⟩

private theorem unbounded_ethernet {limit : Usize} (client : ReceivePolicyClient limit)
    {before after : ArrayLink} {frame : fictionet_interface_frames.Wire (Slice U8)}
    {answer : layer.Arrival (fictionet_interface_packets.ToIp (Slice U8))
      fictionet_interface_frames.Device}
    (run : ArriveEth Mem before frame (answer, after)) :
    ArriveEth Mem (withLimit limit before) frame (answer, withLimit limit after) ∧
      after.receive_limit = before.receive_limit := by
  cases run with
  | decodeErr dec => exact ⟨.decodeErr dec, rfl⟩
  | tagged dec tag => exact ⟨.tagged dec tag, rfl⟩
  | otherUnicast dec untagged cast other => exact ⟨.otherUnicast dec untagged cast other, rfl⟩
  | llc dec untagged cast different accepted payload =>
    exact ⟨.llc dec untagged cast different accepted payload, rfl⟩
  | client dec untagged cast different accepted payload read ran =>
    obtain ⟨projected, same⟩ := client ran
    exact ⟨.client dec untagged cast different accepted payload read projected, same⟩

/-- For a fitting frame the same call under another limit it fits has the actual
answer and only that limit's projection of the actual return. -/
theorem receive_fitting (limit : Usize) (control : ReceivePolicyControl limit)
    {link out : ArrayLink} {now : U64}
    {frame : fictionet_interface_frames.Wire (Slice U8)}
    {answer : layer.Arrival (fictionet_interface_packets.ToIp (Slice U8))
      fictionet_interface_frames.Device}
    (fits : frame.bytes.length ≤ link.receive_limit.val) (fitsNew : frame.bytes.length ≤ limit.val)
    (run : arrive link now frame = ok (answer, out)) :
    arrive (withLimit limit link) now frame = ok (answer, withLimit limit out) ∧
      out.receive_limit = link.receive_limit := by
  have fitsNow : ¬ Slice.len frame.bytes > link.receive_limit := Nat.not_lt_of_ge fits
  have client : ReceivePolicyClient limit := control.client
  have fitsMax : ¬ Slice.len frame.bytes > (withLimit limit link).receive_limit :=
    Nat.not_lt_of_ge fitsNew
  have native := (arrive_effect Mem link now frame _).mp run
  refine ⟨(arrive_effect Mem _ now frame _).mpr ?_, ?_⟩
  all_goals
    cases native with
    | overLimitIp _ _ over => exact (fitsNow over).elim
    | overLimitEth _ _ _ over => exact (fitsNow over).elim
    | ip time medium _ ip => first | exact .ip time medium fitsMax ip | rfl
    | fast4 time medium advanced _ fast read =>
      obtain ⟨step, same⟩ := unbounded_advance (limit := limit) advanced
      first | exact .fast4 time medium step fitsMax fast read | exact same
    | short time medium advanced _ fast short ran =>
      obtain ⟨step, kept⟩ := unbounded_advance (limit := limit) advanced
      obtain ⟨projected, same⟩ := unbounded_short client ran
      first | exact .short time medium step fitsMax fast short projected | exact same.trans kept
    | eth time medium advanced _ ran fast long =>
      obtain ⟨step, kept⟩ := unbounded_advance (limit := limit) advanced
      obtain ⟨projected, same⟩ := unbounded_ethernet client ran
      first | exact .eth time medium step fitsMax projected fast long | exact same.trans kept

end LinkReceiveLimit
