import FictionetLayerLink

/-! # `Link::new`, the one place proofs read it

Effect relation characterizing every branch and initial field value produced
by `Link.new`. Calls to `memory.layout`, `memory.Arenas.fit`, and `nd.Nd.new`
appear directly as callee premises without unfolding them. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

private theorem bind_ok_elim {α β : Type _} {m : Result α} {f : α → Result β} {y : β}
    (h : (do let x ← m; f x) = ok y) : ∃ x, m = ok x ∧ f x = ok y := by
  cases m with
  | ret a => exact ⟨a, rfl, by simpa only [Std.bind_ok] using h⟩
  | vis _ _ => simp at h
  | div => simp at h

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
    {M A N O N6 R6 Ow : Type _}
    (arenas : memory.Arenas M A N O N6 R6 Ow)
    (medium : Medium) (address : Std.Array U8 6#usize)
    (ndState : nd.Nd M A N O N6 R6 Ow) (neighbours : N)
    (link : Link M A N O N6 R6 Ow) : Prop where
  mediumEq : link.medium = medium
  addressEq : link.address = address
  addressesEq : link.addresses = arenas.addresses
  addressesLenEq : link.addresses_len = 0#usize
  ipv4BroadcastsEq : link.ipv4_broadcasts = Std.Array.repeat 5#usize 0#u32
  neighboursEq : link.neighbours = neighbours
  keepMsEq : link.keep_ms = KEEP_MS
  ndEq : link.nd = ndState
  owedEq : link.owed = arenas.owed
  owedStartEq : link.owed_start = 0#usize
  owedLenEq : link.owed_len = 0#usize
  owedUpEq : link.owed_up = Std.Array.repeat 32#usize NOTHING_UP
  owedUpStartEq : link.owed_up_start = 0#usize
  owedUpLenEq : link.owed_up_len = 0#usize
  nowEq : link.now = 0#u64
  dueEq : link.due = core.num.U64.MAX
  unheldSinceEq : link.unheld_since = When.Never
  arpDueEq : link.arp_due = core.num.U64.MAX

/-- The `Link` that `LinkNewFields` describes: `Link::new`'s result, field by field. -/
def newLink
    {M A N O N6 R6 Ow : Type _}
    (arenas : memory.Arenas M A N O N6 R6 Ow)
    (medium : Medium) (address : Std.Array U8 6#usize)
    (ndState : nd.Nd M A N O N6 R6 Ow) (neighbours : N) : Link M A N O N6 R6 Ow :=
  { medium, address
    addresses := arenas.addresses
    addresses_len := 0#usize
    ipv4_broadcasts := Std.Array.repeat 5#usize 0#u32
    neighbours
    keep_ms := KEEP_MS
    nd := ndState
    owed := arenas.owed
    owed_start := 0#usize
    owed_len := 0#usize
    owed_up := Std.Array.repeat 32#usize NOTHING_UP
    owed_up_start := 0#usize
    owed_up_len := 0#usize
    now := 0#u64
    due := core.num.U64.MAX
    unheld_since := When.Never
    arp_due := core.num.U64.MAX }

/-- `LinkNewFields` names every field, so the link it describes is `newLink`. -/
theorem LinkNewFields.eq_newLink
    {M A N O N6 R6 Ow : Type _}
    {arenas : memory.Arenas M A N O N6 R6 Ow}
    {medium : Medium} {address : Std.Array U8 6#usize}
    {ndState : nd.Nd M A N O N6 R6 Ow} {neighbours : N}
    {link : Link M A N O N6 R6 Ow}
    (fields : LinkNewFields arenas medium address ndState neighbours link) :
    link = newLink arenas medium address ndState neighbours := by
  cases link
  cases fields
  simp only at *
  subst_vars
  rfl

/-- Pure branching effect relation of `Link::new`. -/
inductive LinkNewRun
    {M A N O N6 R6 Ow : Type _}
    (mem : memory.Memory M A N O N6 R6 Ow)
    (config : memory.Config) (arenas : memory.Arenas M A N O N6 R6 Ow)
    (medium : Medium) (address : Std.Array U8 6#usize) (source : fictionet_core.entropy.NdSource) :
    Option (Link M A N O N6 R6 Ow) → Prop
  | unfit {layout : memory.Layout} :
      memory.layout config = ok layout →
      memory.Arenas.fit mem arenas layout = ok false →
      LinkNewRun mem config arenas medium address source none
  | badAddress {layout : memory.Layout} :
      memory.layout config = ok layout →
      memory.Arenas.fit mem arenas layout = ok true →
      isInvalidEthAddress medium address = true →
      LinkNewRun mem config arenas medium address source none
  | created {layout : memory.Layout} {ndState : nd.Nd M A N O N6 R6 Ow}
      {nbSlice nbFilled : Slice Neighbour} {nbBack : Slice Neighbour → N}
      {link : Link M A N O N6 R6 Ow} :
      memory.layout config = ok layout →
      memory.Arenas.fit mem arenas layout = ok true →
      isInvalidEthAddress medium address = false →
      nd.Nd.new mem source arenas.own arenas.neighbours6 arenas.routers6 = ok ndState →
      mem.coreconvertAsMutSelf_NeighboursSliceNeighbourInst.as_mut arenas.neighbours =
        ok (nbSlice, nbBack) →
      core.slice.Slice.fill Neighbour.Insts.CoreCloneClone nbSlice NO_NEIGHBOUR = ok nbFilled →
      LinkNewFields arenas medium address ndState (nbBack nbFilled) link →
      LinkNewRun mem config arenas medium address source (some link)

theorem link_new_to_run
    {M A N O N6 R6 Ow : Type _}
    (mem : memory.Memory M A N O N6 R6 Ow)
    (config : memory.Config) (arenas : memory.Arenas M A N O N6 R6 Ow)
    (medium : Medium) (address : Std.Array U8 6#usize) (source : fictionet_core.entropy.NdSource)
    (res : Option (Link M A N O N6 R6 Ow))
    (h : Link.new mem config arenas medium address source = ok res) :
    LinkNewRun mem config arenas medium address source res := by
  unfold Link.new at h
  obtain ⟨layout, hlay, h⟩ := bind_ok_elim h
  obtain ⟨fit, hfit, h⟩ := bind_ok_elim h
  cases fit with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h
    subst h
    exact .unfit hlay hfit
  | true =>
    simp only [↓reduceIte] at h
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
      exact .badAddress hlay hfit hbad
    | false =>
      have h' : (do
        let n ← nd.Nd.new mem source arenas.own arenas.neighbours6 arenas.routers6
        let (s, as_mut_back) ←
          mem.coreconvertAsMutSelf_NeighboursSliceNeighbourInst.as_mut arenas.neighbours
        let s1 ← core.slice.Slice.fill Neighbour.Insts.CoreCloneClone s NO_NEIGHBOUR
        ok (some (Link.mk medium address arenas.addresses 0#usize (Std.Array.repeat 5#usize 0#u32)
          (as_mut_back s1) KEEP_MS n arenas.owed 0#usize 0#usize
          (Std.Array.repeat 32#usize NOTHING_UP) 0#usize 0#usize 0#u64 core.num.U64.MAX
          When.Never core.num.U64.MAX))) = ok res := by
        have hbad' := hbad
        cases medium <;>
          simp only [isInvalidEthAddress, h0, h1, h2, h3, h4, h5, Std.lift, Std.bind_ok] at hbad' h <;>
          simp only [hbad', Bool.false_eq_true, ↓reduceIte] at h <;>
          exact h
      obtain ⟨ndState, hnd, h'⟩ := bind_ok_elim h'
      obtain ⟨⟨nbSlice, nbBack⟩, hnbMut, h'⟩ := bind_ok_elim h'
      obtain ⟨nbFilled, hnbFill, h'⟩ := bind_ok_elim h'
      obtain rfl := Result.ok_injective h'
      exact .created hlay hfit hbad hnd hnbMut hnbFill {
        mediumEq := rfl
        addressEq := rfl
        addressesEq := rfl
        addressesLenEq := rfl
        ipv4BroadcastsEq := rfl
        neighboursEq := rfl
        keepMsEq := rfl
        ndEq := rfl
        owedEq := rfl
        owedStartEq := rfl
        owedLenEq := rfl
        owedUpEq := rfl
        owedUpStartEq := rfl
        owedUpLenEq := rfl
        nowEq := rfl
        dueEq := rfl
        unheldSinceEq := rfl
        arpDueEq := rfl
      }

theorem link_new_of_run
    {M A N O N6 R6 Ow : Type _}
    (mem : memory.Memory M A N O N6 R6 Ow)
    (config : memory.Config) (arenas : memory.Arenas M A N O N6 R6 Ow)
    (medium : Medium) (address : Std.Array U8 6#usize) (source : fictionet_core.entropy.NdSource)
    (res : Option (Link M A N O N6 R6 Ow))
    (r : LinkNewRun mem config arenas medium address source res) :
    Link.new mem config arenas medium address source = ok res := by
  unfold Link.new
  have h0 := array6_index address 0#usize 0 rfl (by decide)
  have h1 := array6_index address 1#usize 1 rfl (by decide)
  have h2 := array6_index address 2#usize 2 rfl (by decide)
  have h3 := array6_index address 3#usize 3 rfl (by decide)
  have h4 := array6_index address 4#usize 4 rfl (by decide)
  have h5 := array6_index address 5#usize 5 rfl (by decide)
  cases r with
  | unfit hlay hfit =>
    simp [hlay, hfit]
  | badAddress hlay hfit hbad =>
    simp only [hlay, hfit, ↓reduceIte, Std.bind_ok]
    cases medium <;>
      simp only [isInvalidEthAddress, h0, h1, h2, h3, h4, h5, Std.lift, Std.bind_ok] at hbad ⊢ <;>
      simp only [hbad, ↓reduceIte]
  | @created layout ndState nbSlice nbFilled nbBack link hlay hfit hbad hnd hnbMut hnbFill hf =>
    have hlinkEq : Link.mk medium address arenas.addresses 0#usize (Std.Array.repeat 5#usize 0#u32)
        (nbBack nbFilled) KEEP_MS ndState arenas.owed 0#usize 0#usize
        (Std.Array.repeat 32#usize NOTHING_UP) 0#usize 0#usize 0#u64 core.num.U64.MAX
        When.Never core.num.U64.MAX = link := by
      cases link
      have e1 := hf.mediumEq; have e2 := hf.addressEq; have e3 := hf.addressesEq
      have e4 := hf.addressesLenEq; have e5 := hf.ipv4BroadcastsEq; have e6 := hf.neighboursEq
      have e7 := hf.keepMsEq; have e8 := hf.ndEq; have e9 := hf.owedEq
      have e10 := hf.owedStartEq; have e11 := hf.owedLenEq; have e12 := hf.owedUpEq
      have e13 := hf.owedUpStartEq; have e14 := hf.owedUpLenEq; have e15 := hf.nowEq
      have e16 := hf.dueEq; have e17 := hf.unheldSinceEq; have e18 := hf.arpDueEq
      dsimp only at e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18
      subst e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18
      rfl
    simp only [hlay, hfit, ↓reduceIte, Std.bind_ok]
    cases medium <;>
      simp only [isInvalidEthAddress, h0, h1, h2, h3, h4, h5, Std.lift, Std.bind_ok] at hbad ⊢ <;>
      simp only [hbad, Bool.false_eq_true, ↓reduceIte, hnd, hnbMut, hnbFill, Std.bind_ok,
        Std.uncurry_apply_pair, ok.injEq, Option.some.injEq] <;>
      exact hlinkEq

/-- Characterization of `Link::new` in terms of `LinkNewRun`. -/
theorem link_new_effect
    {M A N O N6 R6 Ow : Type _}
    (mem : memory.Memory M A N O N6 R6 Ow)
    (config : memory.Config) (arenas : memory.Arenas M A N O N6 R6 Ow)
    (medium : Medium) (address : Std.Array U8 6#usize) (source : fictionet_core.entropy.NdSource)
    (res : Option (Link M A N O N6 R6 Ow)) :
    Link.new mem config arenas medium address source = ok res ↔
      LinkNewRun mem config arenas medium address source res :=
  ⟨link_new_to_run mem config arenas medium address source res,
   link_new_of_run mem config arenas medium address source res⟩

end LinkEffect
