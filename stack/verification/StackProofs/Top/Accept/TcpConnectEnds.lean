import AddressOctets
import StackProofs.Acceptance.Tells
import StackProofs.Top.Glue.PollPublicClockContextObservationsContext
import FictionetStack.Groups.sockets_tcp_calls_active_ends
import FictionetStack.Groups.sockets_tcp_next_ephemeral
import FictionetStack.Groups.ephemeral_port

/-! # `ConnectsTo` from `active_ends`, `draw_port` and `next_ephemeral`

When `active_ends` accepts `(remote, from_)` and gives `(source, drawn)`, the source address is
the one asked for (or one held by the interface), in the family of the remote. Every ephemeral
port drawn by `draw_port` or stepped by `next_ephemeral` is nonzero. Together they yield
`ConnectsTo` for `connect`'s active OPEN. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

/-- `draw_port` always returns a nonzero ephemeral port. -/
theorem draw_port_ne_zero {cx cx' : iface.context.Context} {port : U16}
    (run : iface.context.Context.draw_port cx = ok (port, cx')) : port ≠ 0#u16 := by
  unfold iface.context.Context.draw_port ephemeral_port at run
  obtain ⟨⟨_, _⟩, picked, run⟩ := Library.bind_ok_inv run
  obtain ⟨rfl, _⟩ := Library.ok_pair_inj run
  obtain ⟨⟨w, _⟩, _, picked⟩ := Library.bind_ok_inv picked
  obtain ⟨p, hp, picked⟩ := Library.bind_ok_inv picked
  obtain ⟨rfl, _⟩ := Library.ok_pair_inj picked
  unfold fictionet_layer_tcp.user.ephemeral_port at hp
  obtain ⟨rem, hRem, hp⟩ := Library.bind_ok_inv hp
  obtain ⟨c, hCast, hp⟩ := Library.bind_ok_inv hp
  obtain ⟨rem', hRem', hRemVal⟩ := Library.ok_of_spec (U32.rem_spec (x := w) (y := 16384#u32) (by decide))
  obtain rfl := Library.ok_inj (hRem'.symm.trans hRem)
  have h16384 : (16384#u32 : U32).val = 16384 := rfl
  have hRemLt : rem.val < 16384 := by rw [hRemVal, h16384]; exact Nat.mod_lt _ (by decide)
  obtain rfl := Library.ok_inj hCast
  have hCVal : (UScalar.cast .U16 rem : U16).val = rem.val := by
    simp [UScalar.cast, UScalar.val, Nat.mod_eq_of_lt (by omega : rem.val < 2 ^ 16)]
  have hFirst : fictionet_layer_tcp.user.EPHEMERAL_FIRST.val = 49152 := by
    unfold fictionet_layer_tcp.user.EPHEMERAL_FIRST; rfl
  have hU16Max : U16.max = 65535 := by simp [U16.max, U16.rMax, U16.numBits]
  obtain ⟨q, hq, hqVal⟩ := Library.ok_of_spec
    (U16.add_spec (x := fictionet_layer_tcp.user.EPHEMERAL_FIRST) (y := UScalar.cast .U16 rem) (by omega))
  obtain rfl := Library.ok_inj (hq.symm.trans hp)
  intro hZero
  have := congrArg UScalar.val hZero
  have hZeroVal : (0#u16 : U16).val = 0 := rfl
  omega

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
        cases hFind : (requested4 cx.addressing).find? (sourceOnNetwork4 (core.num.U32.from_be_bytes octets)) with
        | some c =>
          rw [hFind] at hPick; simp only [Option.or_some, Option.some.injEq] at hPick; subst hPick
          exact List.mem_of_find?_eq_some hFind
        | none =>
          rw [hFind] at hPick; simp only [Option.or_none] at hPick
          exact List.mem_of_head?_eq_some hPick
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
        have hMem := List.mem_of_head?_eq_some hHead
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
        have hVal : cidr.address.val = addr.val := by
          have : cidr.address.bv = addr.bv := by rw [← hCandAddr, ← hEq]
          exact congrArg BitVec.toNat this
        refine ⟨⟨(cidr.address.val, cidr.«prefix».val), ?_, ?_⟩, rfl⟩
        · simp only [heldBy, isV6, ↓reduceIte]
          exact List.mem_map.mpr ⟨cidr, hMem, rfl⟩
        · simp only [valueOf, AddressOctets.u128_from_to, hVal]

/-- `active_ends` accepting `(remote, from_)` yields `ConnectsTo` for any nonzero local port matching
`from_.port` when `drawn = false`. -/
theorem connectsTo_of_active_ends {cx : iface.context.Context} {remote : sockets.Endpoint}
    {from_ : sockets.ListenEndpoint} {source : addresses.Address} {drawn : Bool}
    {slot : Usize} {port : U16}
    (run : sockets.tcp_calls.active_ends cx remote from_ = ok (.Ok (source, drawn)))
    (hPort : port ≠ 0#u16) (hFixed : drawn = false → port = from_.port) :
    ConnectsTo cx.addressing remote from_ (.OpenActive slot source port remote.address remote.port) := by
  unfold sockets.tcp_calls.active_ends at run
  have hExtract :
      (match from_.address with | some a => source = a | none => HoldsNow cx.addressing source) ∧
      isV6 source = isV6 remote.address ∧ drawn = decide (from_.port = 0#u16) := by
    cases hRem : remote.address with
    | V4 o =>
      rw [hRem] at run
      simp only [lift, Std.bind_ok] at run
      obtain ⟨b, _, run⟩ := Library.bind_ok_inv run
      split at run
      · cases Library.ok_inj run
      · cases hFrom : from_.address with
        | none =>
          rw [hFrom] at run
          obtain ⟨o1, hSf, run⟩ := Library.bind_ok_inv run
          cases o1 with
          | none => cases Library.ok_inj run
          | some a =>
            obtain ⟨same, hSame, run⟩ := Library.bind_ok_inv run
            obtain ⟨b1, _, run⟩ := Library.bind_ok_inv run
            split at run
            · cases Library.ok_inj run
            · rename_i hOk
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (core.result.Result.Ok.inj (Library.ok_inj run))
              have ⟨hHolds, hFam⟩ := source_for_holdsNow hSf
              exact ⟨hHolds, by rw [hRem]; exact hFam, rfl⟩
        | some a =>
          rw [hFrom] at run
          obtain ⟨b1, _, run⟩ := Library.bind_ok_inv run
          split at run
          · cases Library.ok_inj run
          · obtain ⟨same, hSame, run⟩ := Library.bind_ok_inv run
            obtain ⟨b2, _, run⟩ := Library.bind_ok_inv run
            split at run
            · cases Library.ok_inj run
            · rename_i hOk
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (core.result.Result.Ok.inj (Library.ok_inj run))
              have hSameT : same = true := by
                cases same with
                | true => rfl
                | false => exfalso; exact hOk (by simp)
              have hFam : isV6 source = false := by
                cases source <;> simp_all [isV6]
              exact ⟨rfl, by rw [hRem]; exact hFam, rfl⟩
    | V6 o =>
      rw [hRem] at run
      obtain ⟨i, _, run⟩ := Library.bind_ok_inv run
      split at run
      · cases Library.ok_inj run
      · cases hFrom : from_.address with
        | none =>
          rw [hFrom] at run
          obtain ⟨o1, hSf, run⟩ := Library.bind_ok_inv run
          cases o1 with
          | none => cases Library.ok_inj run
          | some a =>
            obtain ⟨same, hSame, run⟩ := Library.bind_ok_inv run
            obtain ⟨b1, _, run⟩ := Library.bind_ok_inv run
            split at run
            · cases Library.ok_inj run
            · rename_i hOk
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (core.result.Result.Ok.inj (Library.ok_inj run))
              have ⟨hHolds, hFam⟩ := source_for_holdsNow hSf
              exact ⟨hHolds, by rw [hRem]; exact hFam, rfl⟩
        | some a =>
          rw [hFrom] at run
          obtain ⟨b1, _, run⟩ := Library.bind_ok_inv run
          split at run
          · cases Library.ok_inj run
          · obtain ⟨same, hSame, run⟩ := Library.bind_ok_inv run
            obtain ⟨b2, _, run⟩ := Library.bind_ok_inv run
            split at run
            · cases Library.ok_inj run
            · rename_i hOk
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (core.result.Result.Ok.inj (Library.ok_inj run))
              have hSameT : same = true := by
                cases same with
                | true => rfl
                | false => exfalso; exact hOk (by simp)
              have hFam : isV6 source = true := by
                cases source <;> simp_all [isV6]
              exact ⟨rfl, by rw [hRem]; exact hFam, rfl⟩
  obtain ⟨hAddr, hFam, hDrawn⟩ := hExtract
  refine ⟨slot, source, port, rfl, hAddr, hFam, hPort, ?_⟩
  intro hNonZero
  apply hFixed
  rw [hDrawn]
  exact decide_eq_false hNonZero

#print axioms draw_port_ne_zero
#print axioms next_ephemeral_ne_zero
#print axioms source_for_holdsNow
#print axioms connectsTo_of_active_ends

end StackAccept
