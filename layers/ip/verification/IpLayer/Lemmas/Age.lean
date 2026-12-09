import IpLayer.Inv.IpInv.FrameTactic
import IpLayer.Lemmas.PmtuHeld

/-! # The host clock moves on: the learned path MTUs age (`Whole.Ev.age`)

`IpInv` keeps the learned path MTUs that hold at the host's clock. When a call
moves the clock from `s.host.now` to a later `now'`, the estimates that expired
in between are forgotten in the RFC state by one silent `age` event at
`now'` (RFC 1191 6.3, RFC 8201 5.3), and `IpInv` holds of the moved clock and
the aged state (`ip_age`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerAge

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- The RFC state `qa` after the host's clock moved from `s.host.now` to `now'` and the silent
event `ev` at `now'` forgot the learned estimates that expired by then. -/
structure AgeAt
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (now' : U64)
    (ev : Whole.Ev) (qa : Whole.State) : Prop where
  step : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q ev qa
  below_nil : (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).below ev = []
  above_nil : (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).above ev = []
  up_nil : (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).up ev = []
  down_nil : (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).down ev = []
  time_eq : (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).time ev = some now'.val
  inv : IpInv mem c e4 e6 g4 g6 { s with host := { s.host with now := now' } } qa
  /-- Only the learned estimates change. -/
  state_eq : qa = { q with pmtu4 := qa.pmtu4, paths := { q.paths with paths := qa.paths.paths } }

/-- **The clock moves on.** From `IpInv`, moving the host clock to a later `now'` below
`u64::MAX` is one silent `age` event at `now'` that forgets exactly the learned estimates
expired by `now'`, and `IpInv` holds after it. -/
theorem ip_age
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State}
    (hinv : IpInv mem c e4 e6 g4 g6 s q) (now' : U64) (hge : s.host.now.val ≤ now'.val)
    (hlt : now'.val < U64.max) :
    ∃ ev qa, AgeAt mem c e4 e6 g4 g6 s q now' ev qa := by
  obtain ⟨entries4, view4, cache4, floor4⟩ := hinv.pmtu4
  obtain ⟨entries6, view6, count6, paths6, table6⟩ := hinv.pmtu
  let exp4 := s.host.config.path_mtu_expiry_ms.1
  let exp6 := s.host.config.path_mtu_expiry_ms.2
  let keep4 := IpLayerPmtu.keep4At entries4 now' exp4
  let keep6 := IpLayerPmtu.keep6At now' exp6
  let qa : Whole.State :=
    { q with pmtu4 := Whole.Pmtu4Cache.keep q.pmtu4 keep4
             paths := { q.paths with paths := q.paths.paths.filter keep6 } }
  have floor6 : 300000 ≤ exp6.val := by
    have := hinv.expiry6Min; rw [← hinv.cfgEq] at this; exact this
  have aged : Whole.Aged q now'.val keep4 keep6 qa := by
    refine ⟨fun e he hdrop => ?_, rfl⟩
    rw [paths6] at he
    exact IpLayerPmtu.keep6At_dropped floor6 _ 0 e he hdrop
  refine ⟨.age now'.val keep4 keep6, qa,
    { step := aged, below_nil := rfl, above_nil := rfl, up_nil := rfl, down_nil := rfl,
      time_eq := rfl, inv := ?_, state_eq := rfl }⟩
  refine IpInvFrame.inv_frame hinv [.now] [.paths, .pmtu4] (by ip_frame_same) (by ip_frame_same) ?_
  ip_frame_rest
  case limitLeNow => exact Nat.le_trans hinv.limitLeNow hge
  case nowBelowMax => exact hlt
  case paths =>
    obtain ⟨failed, shape, routes, redirect⟩ := hinv.paths
    exact ⟨failed, fun e he => shape e (List.mem_of_mem_filter he), routes, redirect⟩
  case pmtu =>
    refine ⟨entries6, view6, count6, ?_, table6⟩
    change q.paths.paths.filter keep6 = _
    rw [paths6]
    exact (IpLayerPmtu.pmtuPaths_held6_age hge _).symm
  case pmtu4 =>
    refine ⟨entries4, view4, ?_, floor4⟩
    change Whole.Pmtu4Cache.keep q.pmtu4 keep4 = _
    rw [cache4]
    exact (IpLayerPmtu.ipv4CacheAt_age hge _ _ _).symm

end IpLayerAge
