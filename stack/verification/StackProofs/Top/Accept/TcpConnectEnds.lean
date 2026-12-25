import AddressOctets
import StackProofs.Acceptance.Tells
import StackProofs.Top.Glue.PollPublicClockContextObservationsContext
import FictionetStack.Groups.sockets_tcp_calls_active_ends
import FictionetStack.Groups.sockets_tcp_next_ephemeral
import FictionetStack.Groups.ephemeral_port
import TcpLayer.Top.Calls.EphemeralPort

/-! # `ConnectsTo` from `active_ends`, `draw_port` and `next_ephemeral`

When `active_ends` accepts `(remote, from_)` and gives `(source, drawn)`, the source address is
the one asked for (or one held by the interface), in the family of the remote. Every ephemeral
port drawn by `draw_port` or stepped by `next_ephemeral` is nonzero. Together they yield
`ConnectsTo` for `connect`'s active OPEN. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

/-- `draw_port` draws an ephemeral port (RFC 6335 6). -/
theorem draw_port_ephemeral {cx cx' : iface.context.Context} {port : U16}
    (run : iface.context.Context.draw_port cx = ok (port, cx')) : Ephemeral port := by
  unfold iface.context.Context.draw_port ephemeral_port at run
  obtain ⟨⟨_, _⟩, picked, run⟩ := Library.bind_ok_inv run
  obtain ⟨rfl, _⟩ := Library.ok_pair_inj run
  obtain ⟨⟨draw, _⟩, _, picked⟩ := Library.bind_ok_inv picked
  obtain ⟨_, ran, picked⟩ := Library.bind_ok_inv picked
  obtain ⟨rfl, _⟩ := Library.ok_pair_inj picked
  obtain ⟨_, drawn, _, least, _⟩ := TcpTop.ephemeral_port_eq draw
  obtain rfl := Library.ok_inj (drawn.symm.trans ran)
  exact least

theorem draw_port_ne_zero {cx cx' : iface.context.Context} {port : U16}
    (run : iface.context.Context.draw_port cx = ok (port, cx')) : port ≠ 0#u16 := by
  rintro rfl
  exact absurd (draw_port_ephemeral run) (by unfold Ephemeral; decide)

/-- `next_ephemeral` always returns a nonzero port. -/
theorem next_ephemeral_ne_zero {port next : U16}
    (run : sockets.tcp.next_ephemeral port = ok next) : next ≠ 0#u16 := by
  unfold sockets.tcp.next_ephemeral at run
  have hFirst : fictionet_layer_tcp.user.EPHEMERAL_FIRST.val = 49152 := by
    unfold fictionet_layer_tcp.user.EPHEMERAL_FIRST; rfl
  have hU16Max : core.num.U16.MAX.val = U16.max := by
    simp [core.num.U16.MAX, U16.max, U16.rMax, U16.numBits]
  split at run
  · obtain rfl := Library.ok_inj run
    intro hZero
    have := congrArg UScalar.val hZero
    have hZeroVal : (0#u16 : U16).val = 0 := rfl
    omega
  · rename_i hNot
    have hNeMax : port ≠ core.num.U16.MAX := by
      intro eq; apply hNot; simp [eq]
    have hPortLe : port.val ≤ U16.max := by scalar_tac
    have hPortLt : port.val < U16.max := by
      rcases Nat.lt_or_eq_of_le hPortLe with lt | eq
      · exact lt
      · exfalso; apply hNeMax; exact UScalar.eq_of_val_eq (eq.trans hU16Max.symm)
    have hOneVal : (1#u16 : U16).val = 1 := rfl
    obtain ⟨q, hq, hqVal⟩ := Library.ok_of_spec (U16.add_spec (x := port) (y := 1#u16) (by omega))
    obtain rfl := Library.ok_inj (hq.symm.trans run)
    intro hZero
    have := congrArg UScalar.val hZero
    have hZeroVal : (0#u16 : U16).val = 0 := rfl
    omega

/-- An address returned by `Context::source_for` is held by the interface's addressing and has the
same family as the remote address. -/
theorem source_for_holdsNow {cx : iface.context.Context} {remote source : addresses.Address}
    (run : iface.context.Context.source_for cx remote = ok (some source)) :
    HoldsNow cx.addressing source ∧ isV6 source = isV6 remote := by
  cases remote with
  | V4 octets =>
    rw [source_for_v4] at run
    have hMap := Library.ok_inj run
    unfold sourceChoice4 at hMap
    cases hPick : ((requested4 cx.addressing).find? (sourceOnNetwork4 (core.num.U32.from_be_bytes octets))).or
        (requested4 cx.addressing).head? with
    | none => rw [hPick] at hMap; cases hMap
    | some cidr =>
      rw [hPick] at hMap
      simp only [Option.map_some, Option.some.injEq] at hMap
      subst hMap
      have hMem : cidr ∈ requested4 cx.addressing := by
        rcases Option.or_eq_some_iff.mp hPick with found | ⟨_, first⟩
        · exact List.mem_of_find?_eq_some found
        · exact List.mem_of_head? first
      refine ⟨⟨(cidr.address.val, cidr.«prefix».val), ?_, ?_⟩, rfl⟩
      · simp only [heldBy, isV6, Bool.false_eq_true, ↓reduceIte]
        exact List.mem_map.mpr ⟨cidr, hMem, rfl⟩
      · simp only [valueOf, AddressOctets.u32_from_to]
  | V6 octets =>
    by_cases hZero : core.num.U128.from_be_bytes octets = 0#u128
    · rw [source_for_v6_unspecified cx octets hZero] at run
      have hMap := Library.ok_inj run
      cases hHead : (requested6 cx.addressing).head? with
      | none => rw [hHead] at hMap; cases hMap
      | some cidr =>
        rw [hHead] at hMap
        simp only [Option.map_some, Option.some.injEq] at hMap
        subst hMap
        have hMem := List.mem_of_head? hHead
        refine ⟨⟨(cidr.address.val, cidr.«prefix».val), ?_, ?_⟩, rfl⟩
        · simp only [heldBy, isV6, ↓reduceIte]
          exact List.mem_map.mpr ⟨cidr, hMem, rfl⟩
        · simp only [valueOf, AddressOctets.u128_from_to]
    · obtain ⟨choice, hRun, hSel⟩ := source_for_v6 cx octets hZero
      have hMap := Library.ok_inj (hRun.symm.trans run)
      cases choice with
      | none => cases hMap
      | some addr =>
        simp only [Option.map_some, Option.some.injEq] at hMap
        subst hMap
        simp only [FictionetSpec.Ip.Rfc6724SourceSelect6, Option.map_some] at hSel
        obtain ⟨cand, hCandMem, _, hCandAddr, _⟩ := hSel
        obtain ⟨cidr, hMem, hEq⟩ := List.mem_map.mp hCandMem
        have hVal : cidr.address.val = addr.val :=
          congrArg BitVec.toNat ((congrArg (·.address) hEq).trans hCandAddr)
        refine ⟨⟨(cidr.address.val, cidr.«prefix».val), ?_, ?_⟩, rfl⟩
        · simp only [heldBy, isV6, ↓reduceIte]
          exact List.mem_map.mpr ⟨cidr, hMem, rfl⟩
        · simp only [valueOf, AddressOctets.u128_from_to, hVal]

/-- The ends `active_ends` chose: the source asked for, or one the interface holds, in the family of the remote; and the
port is to be drawn where none was asked for. -/
theorem active_ends_chosen {cx : iface.context.Context} {remote : sockets.Endpoint} {from_ : sockets.ListenEndpoint}
    {source : addresses.Address} {drawn : Bool}
    (run : sockets.tcp_calls.active_ends cx remote from_ = ok (.Ok (source, drawn))) :
    (match from_.address with | some a => source = a | none => HoldsNow cx.addressing source) ∧
      isV6 source = isV6 remote.address ∧ drawn = decide (from_.port = 0#u16) := by
  have held := @source_for_holdsNow cx
  simp only [sockets.tcp_calls.active_ends, lift, Std.bind_ok] at run
  repeat' first
    | (simp only [Result.ok.injEq] at run; grind [isV6])
    | split at run
    | obtain ⟨_, _, run⟩ := Library.bind_ok_inv run

/-- `active_ends` accepting `(remote, from_)` yields `ConnectsTo` for the port asked for, or for a nonzero one where
it is to be drawn. -/
theorem connectsTo_of_active_ends {cx : iface.context.Context} {remote : sockets.Endpoint}
    {from_ : sockets.ListenEndpoint} {source : addresses.Address} {drawn : Bool}
    {slot : Usize} {port : U16}
    (run : sockets.tcp_calls.active_ends cx remote from_ = ok (.Ok (source, drawn)))
    (chosen : drawn = true → port ≠ 0#u16) (fixed : drawn = false → port = from_.port) :
    ConnectsTo cx.addressing remote from_ (.OpenActive slot source port remote.address remote.port) := by
  obtain ⟨address, family, rfl⟩ := active_ends_chosen run
  refine ⟨slot, source, port, rfl, address, family, ?_, fun asked => fixed (decide_eq_false asked)⟩
  by_cases zero : from_.port = 0#u16
  · exact chosen (decide_eq_true zero)
  · rwa [fixed (decide_eq_false zero)]

#print axioms draw_port_ne_zero
#print axioms next_ephemeral_ne_zero
#print axioms source_for_holdsNow
#print axioms connectsTo_of_active_ends

end StackAccept
