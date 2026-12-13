import FictionetLayerLink
import Library

/-! # `Link::new`, the one place proofs read it

Effect relation characterizing every branch and initial field value produced
by `Link.new`. Calls to `memory.layout`, `memory.Arenas.fit`, and `nd.Nd.new`
appear directly as callee premises without unfolding them. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

/-- Pure Ethernet-address validity check performed by `Link.new`. -/
def isInvalidEthAddress (medium : Medium) (address : Std.Array U8 6#usize) : Bool :=
  let isEth := match medium with | .Ethernet => true | .Ip => false
  let b0 := address.val[0]'(by rw [address.property]; decide)
  let b1 := address.val[1]'(by rw [address.property]; decide)
  let b2 := address.val[2]'(by rw [address.property]; decide)
  let b3 := address.val[3]'(by rw [address.property]; decide)
  let b4 := address.val[4]'(by rw [address.property]; decide)
  let b5 := address.val[5]'(by rw [address.property]; decide)
  let lowBit := b0 &&& 1#u8
  let allOr := ((((b0 ||| b1) ||| b2) ||| b3) ||| b4) ||| b5
  isEth && ((lowBit != 0#u8) || decide (allOr = 0#u8))

private theorem array6_index (a : Std.Array U8 6#usize) (i : Usize) (n : Nat)
    (heq : i.val = n) (hi : n < 6) :
    Std.Array.index_usize a i = ok (a.val[n]'(by rw [a.property]; exact hi)) := by
  unfold Std.Array.index_usize
  simp only [Std.Array.getElem?_Usize_eq, heq]
  rw [List.getElem?_eq_getElem (by rw [a.property]; exact hi)]

/-- Named initial fields of a `Link` constructed by `Link.new`. -/
structure LinkNewFields
    {M A N O N6 R6 D6 Ow OU : Type _}
    (arenas : memory.Arenas M A N O N6 R6 D6 Ow OU)
    (medium : Medium) (address : Std.Array U8 6#usize) (deviceMtu : U32)
    (ndState : nd.Nd M A N O N6 R6 D6 Ow OU) (neighbours : N) (owedUp : OU)
    (broadcastsCapacity : Usize) (upwardNotices : Usize) (unreachable : U64)
    (link : Link M A N O N6 R6 D6 Ow OU) : Prop where
  mediumEq : link.medium = medium
  receiveLimitEq : link.receive_limit = core.num.Usize.MAX
  deviceMtuEq : link.device_mtu = deviceMtu
  addressEq : link.address = address
  addressesEq : link.addresses = arenas.addresses
  addressesLenEq : link.addresses_len = 0#usize
  ipv4BroadcastsEq : link.ipv4_broadcasts = arenas.broadcasts
  broadcastsCapacityEq : link.broadcasts_capacity = broadcastsCapacity
  broadcastsLenEq : link.broadcasts_len = 0#usize
  neighboursEq : link.neighbours = neighbours
  neighboursUsedEq : link.neighbours_used = 0#usize
  neighbourHintEq : link.neighbour_hint = NeighbourHint.EMPTY
  keepMsEq : link.keep_ms = KEEP_MS
  unreachableMsEq : link.unreachable_ms = unreachable
  resolutionSerialEq : link.resolution_serial = 0#u64
  ndEq : link.nd = ndState
  owedEq : link.owed = arenas.owed
  owedStartEq : link.owed_start = 0#usize
  owedLenEq : link.owed_len = 0#usize
  owedUpEq : link.owed_up = owedUp
  owedUpStartEq : link.owed_up_start = 0#usize
  owedUpLenEq : link.owed_up_len = 0#usize
  upwardNoticesEq : link.upward_notices = upwardNotices
  nowEq : link.now = 0#u64
  dueEq : link.due = core.num.U64.MAX
  arpDueEq : link.arp_due = core.num.U64.MAX
  deferredEq : link.deferred = When.Never
  lastDeferralEq : link.last_deferral = When.Never
  priorDeferralEq : link.prior_deferral = When.Never

/-- The `Link` that `LinkNewFields` describes: `Link::new`'s result, field by field. -/
def newLink
    {M A N O N6 R6 D6 Ow OU : Type _}
    (arenas : memory.Arenas M A N O N6 R6 D6 Ow OU)
    (medium : Medium) (address : Std.Array U8 6#usize) (deviceMtu : U32)
    (ndState : nd.Nd M A N O N6 R6 D6 Ow OU) (neighbours : N) (owedUp : OU)
    (broadcastsCapacity : Usize) (upwardNotices : Usize) (unreachable : U64) :
    Link M A N O N6 R6 D6 Ow OU :=
  { medium
    receive_limit := core.num.Usize.MAX
    device_mtu := deviceMtu
    address
    addresses := arenas.addresses
    addresses_len := 0#usize
    ipv4_broadcasts := arenas.broadcasts
    broadcasts_capacity := broadcastsCapacity
    broadcasts_len := 0#usize
    neighbours
    neighbours_used := 0#usize
    neighbour_hint := NeighbourHint.EMPTY
    keep_ms := KEEP_MS
    unreachable_ms := unreachable
    resolution_serial := 0#u64
    nd := ndState
    owed := arenas.owed
    owed_start := 0#usize
    owed_len := 0#usize
    owed_up := owedUp
    owed_up_start := 0#usize
    owed_up_len := 0#usize
    upward_notices := upwardNotices
    now := 0#u64
    due := core.num.U64.MAX
    arp_due := core.num.U64.MAX
    deferred := When.Never
    last_deferral := When.Never
    prior_deferral := When.Never }

/-- `LinkNewFields` names every field, so the link it describes is `newLink`. -/
theorem LinkNewFields.eq_newLink
    {M A N O N6 R6 D6 Ow OU : Type _}
    {arenas : memory.Arenas M A N O N6 R6 D6 Ow OU}
    {medium : Medium} {address : Std.Array U8 6#usize} {deviceMtu : U32}
    {ndState : nd.Nd M A N O N6 R6 D6 Ow OU} {neighbours : N} {owedUp : OU}
    {broadcastsCapacity : Usize} {upwardNotices : Usize} {unreachable : U64}
    {link : Link M A N O N6 R6 D6 Ow OU}
    (fields : LinkNewFields arenas medium address deviceMtu ndState neighbours owedUp
      broadcastsCapacity upwardNotices unreachable link) :
    link = newLink arenas medium address deviceMtu ndState neighbours owedUp
      broadcastsCapacity upwardNotices unreachable := by
  cases link
  cases fields
  simp only at *
  subst_vars
  rfl

theorem min_device_mtu_eq : MIN_DEVICE_MTU = 68#u32 := by unfold MIN_DEVICE_MTU; rfl

theorem max_device_mtu_eq : MAX_DEVICE_MTU = ok 65535#u32 := by
  unfold MAX_DEVICE_MTU
  rw [ok.injEq]
  apply UScalar.eq_of_val_eq
  simp [UScalar.cast, core.num.U16.MAX]
  decide

/-- Pure branching effect relation of `Link::new`. -/
inductive LinkNewRun
    {M A N O N6 R6 D6 Ow OU : Type _}
    (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    (config : memory.Config) (arenas : memory.Arenas M A N O N6 R6 D6 Ow OU)
    (medium : Medium) (address : Std.Array U8 6#usize) (sources : Sources)
    (deviceMtu : U32) :
    Option (Link M A N O N6 R6 D6 Ow OU) → Prop
  | unfit {layout : memory.Layout}
      (layoutCall : memory.layout config = ok layout)
      (fitCall : memory.Arenas.fit mem arenas layout = ok false) :
      LinkNewRun mem config arenas medium address sources deviceMtu none
  | zeroHold {layout : memory.Layout}
      (layoutCall : memory.layout config = ok layout)
      (fitCall : memory.Arenas.fit mem arenas layout = ok true)
      (zeroHold : config.unreachable_ms = 0#u64) :
      LinkNewRun mem config arenas medium address sources deviceMtu none
  | mtuOutOfRange {layout : memory.Layout}
      (layoutCall : memory.layout config = ok layout)
      (fitCall : memory.Arenas.fit mem arenas layout = ok true)
      (holdPos : 0 < config.unreachable_ms.val)
      (outside : deviceMtu.val < 68 ∨ 65535 < deviceMtu.val) :
      LinkNewRun mem config arenas medium address sources deviceMtu none
  | badAddress {layout : memory.Layout}
      (layoutCall : memory.layout config = ok layout)
      (fitCall : memory.Arenas.fit mem arenas layout = ok true)
      (holdPos : 0 < config.unreachable_ms.val)
      (mtuMin : 68 ≤ deviceMtu.val)
      (mtuLe : deviceMtu.val ≤ 65535)
      (invalid : isInvalidEthAddress medium address = true) :
      LinkNewRun mem config arenas medium address sources deviceMtu none
  | created {layout : memory.Layout} {ndState : nd.Nd M A N O N6 R6 D6 Ow OU}
      {nbSlice nbFilled : Slice Neighbour} {nbBack : Slice Neighbour → N}
      {upSlice upFilled : Slice OwedUp} {upBack : Slice OwedUp → OU}
      {link : Link M A N O N6 R6 D6 Ow OU}
      (layoutCall : memory.layout config = ok layout)
      (fitCall : memory.Arenas.fit mem arenas layout = ok true)
      (holdPos : 0 < config.unreachable_ms.val)
      (mtuMin : 68 ≤ deviceMtu.val)
      (mtuLe : deviceMtu.val ≤ 65535)
      (valid : isInvalidEthAddress medium address = false)
      (ndCall : nd.Nd.new mem sources.nd sources.dad arenas.own arenas.neighbours6 arenas.routers6
        arenas.destinations6 deviceMtu = ok ndState)
      (nbMut : mem.coreconvertAsMutSelf_NeighboursSliceNeighbourInst.as_mut arenas.neighbours =
        ok (nbSlice, nbBack))
      (nbFill : core.slice.Slice.fill Neighbour.Insts.CoreCloneClone nbSlice NO_NEIGHBOUR = ok nbFilled)
      (upMut : mem.coreconvertAsMutSelf_OwedUpSliceOwedUpInst.as_mut arenas.owed_up =
        ok (upSlice, upBack))
      (upFill : core.slice.Slice.fill OwedUp.Insts.CoreCloneClone upSlice NOTHING_UP = ok upFilled)
      (fields : LinkNewFields arenas medium address deviceMtu ndState (nbBack nbFilled) (upBack upFilled)
        config.addresses config.upward_notices config.unreachable_ms link) :
      LinkNewRun mem config arenas medium address sources deviceMtu (some link)

theorem link_new_to_run
    {M A N O N6 R6 D6 Ow OU : Type _}
    (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    (config : memory.Config) (arenas : memory.Arenas M A N O N6 R6 D6 Ow OU)
    (medium : Medium) (address : Std.Array U8 6#usize) (sources : Sources)
    (deviceMtu : U32)
    (res : Option (Link M A N O N6 R6 D6 Ow OU))
    (h : Link.new mem config arenas medium address sources deviceMtu = ok res) :
    LinkNewRun mem config arenas medium address sources deviceMtu res := by
  unfold Link.new at h
  obtain ⟨layout, hlay, h⟩ := Library.bind_ok_inv h
  obtain ⟨fit, hfit, h⟩ := Library.bind_ok_inv h
  rw [min_device_mtu_eq, max_device_mtu_eq, Std.bind_ok] at h
  cases fit with
  | false =>
    simp only [Bool.false_eq_true, not_false_eq_true, decide_true, Bool.true_or, ↓reduceIte,
      ok.injEq] at h
    subst h
    exact .unfit hlay hfit
  | true =>
    by_cases hzero : config.unreachable_ms = 0#u64
    · simp only [not_true_eq_false, decide_false, Bool.false_or, hzero, decide_true, Bool.true_or,
        ↓reduceIte, ok.injEq] at h
      subst h
      exact .zeroHold hlay hfit hzero
    · have hpos : 0 < config.unreachable_ms.val :=
        Nat.pos_of_ne_zero fun hz => hzero (UScalar.eq_of_val_eq hz)
      by_cases hlow : deviceMtu < 68#u32
      · have hlo : deviceMtu.val < 68 := by scalar_tac
        simp only [not_true_eq_false, decide_false, Bool.false_or, hzero, hlow, decide_true,
          Bool.true_or, ↓reduceIte, ok.injEq] at h
        subst h
        exact .mtuOutOfRange hlay hfit hpos (Or.inl hlo)
      · have hlo : 68 ≤ deviceMtu.val := by scalar_tac
        by_cases hover : deviceMtu > 65535#u32
        · have hgt : 65535 < deviceMtu.val := by scalar_tac
          simp only [not_true_eq_false, decide_false, Bool.false_or, hzero, hlow, hover, decide_true,
            Bool.or_true, ↓reduceIte, ok.injEq] at h
          subst h
          exact .mtuOutOfRange hlay hfit hpos (Or.inr hgt)
        · have hle : deviceMtu.val ≤ 65535 := by scalar_tac
          simp only [not_true_eq_false, decide_false, Bool.false_or, hzero, hlow, hover, Bool.false_eq_true,
            ↓reduceIte] at h
          have h0 := array6_index address 0#usize 0 rfl (by decide)
          have h1 := array6_index address 1#usize 1 rfl (by decide)
          have h2 := array6_index address 2#usize 2 rfl (by decide)
          have h3 := array6_index address 3#usize 3 rfl (by decide)
          have h4 := array6_index address 4#usize 4 rfl (by decide)
          have h5 := array6_index address 5#usize 5 rfl (by decide)
          cases hbad : isInvalidEthAddress medium address with
          | true =>
            have hnone : ok none = ok res := by
              have hbad' := hbad
              cases medium <;>
                simp only [isInvalidEthAddress, h0, h1, h2, h3, h4, h5, Std.lift, Std.bind_ok] at hbad' h <;>
                simp only [hbad', ↓reduceIte] at h <;>
                exact h
            obtain rfl := Result.ok_injective hnone
            exact .badAddress hlay hfit hpos hlo hle hbad
          | false =>
            have h' : (do
              let n ← nd.Nd.new mem sources.nd sources.dad arenas.own arenas.neighbours6 arenas.routers6
                arenas.destinations6 deviceMtu
              let (s, as_mut_back) ←
                mem.coreconvertAsMutSelf_NeighboursSliceNeighbourInst.as_mut arenas.neighbours
              let s1 ← core.slice.Slice.fill Neighbour.Insts.CoreCloneClone s NO_NEIGHBOUR
              let (s2, as_mut_back1) ←
                mem.coreconvertAsMutSelf_OwedUpSliceOwedUpInst.as_mut arenas.owed_up
              let s3 ← core.slice.Slice.fill OwedUp.Insts.CoreCloneClone s2 NOTHING_UP
              ok (some (newLink arenas medium address deviceMtu n (as_mut_back s1) (as_mut_back1 s3)
                config.addresses config.upward_notices config.unreachable_ms))) = ok res := by
              have hbad' := hbad
              cases medium <;>
                simp only [isInvalidEthAddress, h0, h1, h2, h3, h4, h5, Std.lift, Std.bind_ok] at hbad' h <;>
                simp only [hbad', Bool.false_eq_true, ↓reduceIte] at h <;>
                exact h
            obtain ⟨ndState, hnd, h'⟩ := Library.bind_ok_inv h'
            obtain ⟨⟨nbSlice, nbBack⟩, hnbMut, h'⟩ := Library.bind_ok_inv h'
            obtain ⟨nbFilled, hnbFill, h'⟩ := Library.bind_ok_inv h'
            obtain ⟨⟨upSlice, upBack⟩, hupMut, h'⟩ := Library.bind_ok_inv h'
            obtain ⟨upFilled, hupFill, h'⟩ := Library.bind_ok_inv h'
            obtain rfl := Result.ok_injective h'
            exact .created hlay hfit hpos hlo hle hbad hnd hnbMut hnbFill hupMut hupFill {
              mediumEq := rfl
              receiveLimitEq := rfl
              deviceMtuEq := rfl
              addressEq := rfl
              addressesEq := rfl
              addressesLenEq := rfl
              ipv4BroadcastsEq := rfl
              broadcastsCapacityEq := rfl
              broadcastsLenEq := rfl
              neighboursEq := rfl
              neighboursUsedEq := rfl
              neighbourHintEq := rfl
              keepMsEq := rfl
              unreachableMsEq := rfl
              resolutionSerialEq := rfl
              ndEq := rfl
              owedEq := rfl
              owedStartEq := rfl
              owedLenEq := rfl
              owedUpEq := rfl
              owedUpStartEq := rfl
              owedUpLenEq := rfl
              upwardNoticesEq := rfl
              nowEq := rfl
              dueEq := rfl
              arpDueEq := rfl
              deferredEq := rfl
              lastDeferralEq := rfl
              priorDeferralEq := rfl
            }

theorem link_new_of_run
    {M A N O N6 R6 D6 Ow OU : Type _}
    (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    (config : memory.Config) (arenas : memory.Arenas M A N O N6 R6 D6 Ow OU)
    (medium : Medium) (address : Std.Array U8 6#usize) (sources : Sources)
    (deviceMtu : U32)
    (res : Option (Link M A N O N6 R6 D6 Ow OU))
    (r : LinkNewRun mem config arenas medium address sources deviceMtu res) :
    Link.new mem config arenas medium address sources deviceMtu = ok res := by
  unfold Link.new
  have h0 := array6_index address 0#usize 0 rfl (by decide)
  have h1 := array6_index address 1#usize 1 rfl (by decide)
  have h2 := array6_index address 2#usize 2 rfl (by decide)
  have h3 := array6_index address 3#usize 3 rfl (by decide)
  have h4 := array6_index address 4#usize 4 rfl (by decide)
  have h5 := array6_index address 5#usize 5 rfl (by decide)
  match r with
  | .unfit (layoutCall := hlay) (fitCall := hfit) =>
    simp [hlay, hfit, min_device_mtu_eq, max_device_mtu_eq]
  | .zeroHold (layoutCall := hlay) (fitCall := hfit) (zeroHold := hzero) =>
    simp [hlay, hfit, min_device_mtu_eq, max_device_mtu_eq, hzero]
  | .mtuOutOfRange (layoutCall := hlay) (fitCall := hfit) (holdPos := _) (outside := outside) =>
    have out : deviceMtu < 68#u32 ∨ deviceMtu > 65535#u32 := by
      rcases outside with small | large
      · left; scalar_tac
      · right; scalar_tac
    rcases out with small | large <;>
      simp [min_device_mtu_eq, max_device_mtu_eq, *]
  | .badAddress (layoutCall := hlay) (fitCall := hfit) (holdPos := hpos) (mtuMin := hlo) (mtuLe := hle)
      (invalid := hbad) =>
    have hnz : config.unreachable_ms ≠ 0#u64 := fun hz => by
      have : config.unreachable_ms.val = 0 := congrArg UScalar.val hz
      omega
    have hnotsmall : ¬ deviceMtu < 68#u32 := by scalar_tac
    have hnotgt : ¬ deviceMtu > 65535#u32 := by scalar_tac
    simp only [hlay, hfit, min_device_mtu_eq, max_device_mtu_eq, not_true_eq_false, decide_false, Bool.false_or,
      hnz, hnotsmall, hnotgt, Bool.false_eq_true, ↓reduceIte, Std.bind_ok]
    cases medium <;>
      simp only [isInvalidEthAddress, h0, h1, h2, h3, h4, h5, Std.lift, Std.bind_ok] at hbad ⊢ <;>
      simp only [hbad, ↓reduceIte]
  | .created (layoutCall := hlay) (fitCall := hfit) (holdPos := hpos) (mtuMin := hlo) (mtuLe := hle)
      (valid := hbad) (ndCall := hnd) (nbMut := hnbMut) (nbFill := hnbFill) (upMut := hupMut)
      (upFill := hupFill) (fields := hf) =>
    have hnz : config.unreachable_ms ≠ 0#u64 := fun hz => by
      have : config.unreachable_ms.val = 0 := congrArg UScalar.val hz
      omega
    have hnotsmall : ¬ deviceMtu < 68#u32 := by scalar_tac
    have hnotgt : ¬ deviceMtu > 65535#u32 := by scalar_tac
    have hlinkEq := hf.eq_newLink.symm
    unfold newLink at hlinkEq
    simp only [hlay, hfit, min_device_mtu_eq, max_device_mtu_eq, not_true_eq_false, decide_false, Bool.false_or,
      hnz, hnotsmall, hnotgt, Bool.false_eq_true, ↓reduceIte, Std.bind_ok]
    cases medium <;>
      simp only [isInvalidEthAddress, h0, h1, h2, h3, h4, h5, Std.lift, Std.bind_ok] at hbad ⊢ <;>
      simp only [hbad, Bool.false_eq_true, ↓reduceIte, hnd, hnbMut, hnbFill, hupMut, hupFill,
        Std.bind_ok, Std.uncurry_apply_pair, ok.injEq, Option.some.injEq] <;>
      exact hlinkEq

/-- Characterization of `Link::new` in terms of `LinkNewRun`. -/
theorem link_new_effect
    {M A N O N6 R6 D6 Ow OU : Type _}
    (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    (config : memory.Config) (arenas : memory.Arenas M A N O N6 R6 D6 Ow OU)
    (medium : Medium) (address : Std.Array U8 6#usize) (sources : Sources)
    (deviceMtu : U32)
    (res : Option (Link M A N O N6 R6 D6 Ow OU)) :
    Link.new mem config arenas medium address sources deviceMtu = ok res ↔
      LinkNewRun mem config arenas medium address sources deviceMtu res :=
  ⟨link_new_to_run mem config arenas medium address sources deviceMtu res,
   link_new_of_run mem config arenas medium address sources deviceMtu res⟩

/-- `Link::new` keeps the configured failed-neighbour hold. -/
theorem link_new_unreachable_ms
    {M A N O N6 R6 D6 Ow OU : Type _}
    (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    (config : memory.Config) (arenas : memory.Arenas M A N O N6 R6 D6 Ow OU)
    (medium : Medium) (address : Std.Array U8 6#usize) (sources : Sources)
    (deviceMtu : U32)
    (link : Link M A N O N6 R6 D6 Ow OU)
    (h : Link.new mem config arenas medium address sources deviceMtu = ok (some link)) :
    link.unreachable_ms = config.unreachable_ms := by
  match link_new_to_run mem config arenas medium address sources deviceMtu _ h with
  | .created (fields := fields) .. => exact fields.unreachableMsEq

/-- `Link::new` keeps the configured ordinary upward notice limit. -/
theorem link_new_upward_notices
    {M A N O N6 R6 D6 Ow OU : Type _}
    (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    (config : memory.Config) (arenas : memory.Arenas M A N O N6 R6 D6 Ow OU)
    (medium : Medium) (address : Std.Array U8 6#usize) (sources : Sources)
    (deviceMtu : U32)
    (link : Link M A N O N6 R6 D6 Ow OU)
    (h : Link.new mem config arenas medium address sources deviceMtu = ok (some link)) :
    link.upward_notices = config.upward_notices := by
  match link_new_to_run mem config arenas medium address sources deviceMtu _ h with
  | .created (fields := fields) .. => exact fields.upwardNoticesEq

/-- `Link::new` starts with no deferral mark. -/
theorem link_new_deferred
    {M A N O N6 R6 D6 Ow OU : Type _}
    (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    (config : memory.Config) (arenas : memory.Arenas M A N O N6 R6 D6 Ow OU)
    (medium : Medium) (address : Std.Array U8 6#usize) (sources : Sources)
    (deviceMtu : U32)
    (link : Link M A N O N6 R6 D6 Ow OU)
    (h : Link.new mem config arenas medium address sources deviceMtu = ok (some link)) :
    link.deferred = .Never := by
  match link_new_to_run mem config arenas medium address sources deviceMtu _ h with
  | .created (fields := fields) .. => exact fields.deferredEq

/-- `Link::new` keeps the configured device MTU, bounded by 65535. -/
theorem link_new_device_mtu
    {M A N O N6 R6 D6 Ow OU : Type _}
    (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    (config : memory.Config) (arenas : memory.Arenas M A N O N6 R6 D6 Ow OU)
    (medium : Medium) (address : Std.Array U8 6#usize) (sources : Sources)
    (deviceMtu : U32)
    (link : Link M A N O N6 R6 D6 Ow OU)
    (h : Link.new mem config arenas medium address sources deviceMtu = ok (some link)) :
    link.device_mtu = deviceMtu ∧ deviceMtu.val ≤ 65535 := by
  match link_new_to_run mem config arenas medium address sources deviceMtu _ h with
  | .created (mtuLe := hle) (fields := fields) .. => exact ⟨fields.deviceMtuEq, hle⟩

/-- A successfully constructed link has at least the minimum IPv4 device MTU. -/
theorem link_new_device_mtu_min
    {M A N O N6 R6 D6 Ow OU : Type _}
    (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    (config : memory.Config) (arenas : memory.Arenas M A N O N6 R6 D6 Ow OU)
    (medium : Medium) (address : Std.Array U8 6#usize) (sources : Sources)
    (deviceMtu : U32)
    (link : Link M A N O N6 R6 D6 Ow OU)
    (h : Link.new mem config arenas medium address sources deviceMtu = ok (some link)) :
    68 ≤ deviceMtu.val := by
  match link_new_to_run mem config arenas medium address sources deviceMtu _ h with
  | .created (mtuMin := minimum) .. => exact minimum

end LinkEffect
